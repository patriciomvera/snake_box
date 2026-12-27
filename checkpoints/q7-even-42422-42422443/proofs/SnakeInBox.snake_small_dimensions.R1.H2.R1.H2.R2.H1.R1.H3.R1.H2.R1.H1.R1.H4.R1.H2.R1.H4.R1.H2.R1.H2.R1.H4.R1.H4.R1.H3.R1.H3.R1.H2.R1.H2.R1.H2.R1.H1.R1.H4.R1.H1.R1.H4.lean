import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s38345 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227993) (lf 8560118003799113007142) (lf 155653)) (node (lf 3825541159) (lf 7527082324569524437036) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 1144031961552978006) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 1153002877996924942) (lf 811083) (lf 811083))) (node (node (lf 1006739467) (lf 3473791) (lf 1044957171689521208) (lf 1006739467)) (node (lf 132503030833297) (lf 1080958476622889004) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 1022435872064864268) (lf 1728595) (lf 1728595)) (node (lf 9445818464107209818288) (lf 6789095454835348815892) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147925139) (lf 100064618463286) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 918834387595395126) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687688) (lf 140752723378208) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050675347516) (lf 7674638250666331865110) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 103364831641740) (lf 1135024762902249558) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228358193) (lf 8855419052257054507084) (lf 4228358193) (lf 4228358193)) (node (lf 1859747) (lf 140752723673156) (lf 1859747) (lf 1859747)) (node (lf 3326229) (lf 7969741125347505913888) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3424613) (lf 8560118009296671146032) (lf 1335435)) (node (lf 15637815465) (lf 8855256905078282829868) (lf 15637815465) (lf 15637815465)) (node (lf 14698504387) (lf 9371981937213971415130) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 7674539167076483022862) (lf 7315693613) (lf 7315693613))) (node (node (lf 13758472331) (lf 981879285692973100) (lf 1153049060572987452) (lf 13758472331)) (node (lf 1466515) (lf 8043699249423435006004) (lf 1466515) (lf 1466515)) (node (lf 5570600981) (lf 1022435872199081998) (lf 5570600981) (lf 5570600981)) (node (lf 2023603) (lf 6936804515414115024916) (lf 2023603) (lf 2023603))) (node (node (lf 963870386017198214) (lf 1135007169977434117) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8120639543) (lf 9298122883533751631926) (lf 8120639543) (lf 8120639543)) (node (lf 6510305357) (lf 1044959919260631078) (lf 6510305357) (lf 6510305357)) (node (lf 141304358887647) (lf 8560145016600784257046) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 270353) (lf 1144034161046044762) (lf 270353) (lf 270353)) (node (lf 13356277955) (lf 1035940072535146572) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 6493893502061884063756) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 999900283083882528) (lf 3244337) (lf 3244337)))) (node (node (node (lf 122887) (lf 3375473) (lf 7969930285327948841008) (lf 122887)) (node (lf 130304812916909) (lf 1008900880974069804) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 1035953266674679908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 7674593210272011567118) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 1144008872278605868) (lf 140752388128836) (lf 3288473613)) (node (lf 103915996995733) (lf 963869284357554228) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748119) (lf 1022401787874983958) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 999913476418306068) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877015) (lf 1080976069815566412) (lf 14563877015) (lf 14563877015)) (node (lf 12819259547) (lf 1026920778652483638) (lf 12819259547) (lf 12819259547)) (node (lf 139653010940122) (lf 882806688678707256) (lf 139653010940122) (lf 139653010940122)) (node (lf 1157564759124345056) (lf 6051252716781923729434) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 88255274414891845003001860) (lf 1080989263955099748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878649892996) (lf 1144034160575987790) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 6936696424625011425292) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 7969885240535582031904) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187975) (lf 3473785) (lf 7674701319752812838968) (lf 1187975)) (node (lf 16040583311) (lf 981879284820557868) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192781) (lf 1144046255204139120) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 1153024868229808142) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1543675923) (lf 1035926877187244037) (lf 1153049061915164752) (lf 1543675923)) (node (lf 1499191) (lf 9371972909123995729972) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 1022424877887946778) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 6125039690877872898070) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698111123) (lf 131950321729614) (lf 14698111123) (lf 14698111123)) (node (lf 16980091053) (lf 1026932871938031692) (lf 16980091053) (lf 16980091053)) (node (lf 123709622460577) (lf 972880880249536572) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 1153022670011826202) (lf 3260681) (lf 3260681))) (node (node (lf 10846928731713944436742) (lf 1144040758250029158) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1035945575395639430) (lf 8855419057754612645974) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608659625) (lf 1153024868095590412) (lf 128108608659625) (lf 128108608659625)) (node (lf 3342663) (lf 6936804524210208047140) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 999907980068044838) (lf 286731)) (node (lf 7046766629) (lf 8412526040109193527340) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 8855446081551400173658) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 6493929531958414721038) (lf 1941707) (lf 1941707))) (node (node (lf 10403029131) (lf 9060335621) (lf 7969849227131725791292) (lf 10403029131)) (node (lf 3557187619) (lf 9372080991117006307372) (lf 3557187619) (lf 3557187619)) (node (lf 6107586627) (lf 1022401787338113038) (lf 6107586627) (lf 6107586627)) (node (lf 958563) (lf 7674566191972782178324) (lf 958563) (lf 958563))) (node (node (lf 3691192343) (lf 1008906381149601846) (lf 3691192343) (lf 3691192343)) (node (lf 105015642742935) (lf 1008906378532208694) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905540248) (lf 846766896543399972) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153060609204256956) (lf 7010591492808599076886) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 2214780943) (lf 1026940570734198874) (lf 2214780943) (lf 2214780943)) (node (lf 4228259873) (lf 8412724216084984234060) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076773038304280612) (lf 1044959921408114758) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440927) (lf 6936768493214165762080) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597603) (lf 3408231) (lf 7305757426680649449520) (lf 1597603)) (node (lf 26941055131685) (lf 918828887218683948) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448837) (lf 1135026961187274842) (lf 5436448837) (lf 5436448837)) (node (lf 16175177957) (lf 6789122473134578204686) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046280383705464964) (lf 1026915282100977708) (lf 999917877283455038) (lf 7527046280383705464964)) (node (lf 29140480991253) (lf 918833288083767348) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973254165) (lf 1022401787740766228) (lf 5973254165) (lf 5973254165)) (node (lf 1108019663920054450) (lf 999900282278576148) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214797335) (lf 1144014369836744758) (lf 2214797335) (lf 2214797335)) (node (lf 94300641405253634983526424) (lf 8486484158687564480566) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389353549) (lf 1022420481317765168) (lf 8389353549) (lf 8389353549)) (node (lf 140203773386943) (lf 1153029266813255702) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123156108083344) (lf 1035951068658057312) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161600707) (lf 9372026965513663807564) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 6789068428839538032652) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391797) (lf 7674692299359418548256) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1171591) (lf 3482023) (lf 1153040263674527792) (lf 1171591)) (node (lf 1062952877965025444) (lf 1144008871808450604) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535523139599) (lf 9298240002412830916708) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735119) (lf 999895883829346318) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436219409) (lf 819754097288069172) (lf 1153035867104346182) (lf 5436219409)) (node (lf 134702859493557) (lf 8412697181293080428596) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441649815) (lf 1022420479572934678) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 140752387735572) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 112159246712908) (lf 12416458905) (lf 12416458905)) (node (lf 12617924762) (lf 1035927977907241014) (lf 12617924762) (lf 12617924762)) (node (lf 6510288977) (lf 1022435875017654328) (lf 6510288977) (lf 6510288977)) (node (lf 3195139) (lf 7674566195271317061658) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436579) (lf 1135032459349426276) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 1135032458745249870) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 1153011673955860492) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522881) (lf 999913477223612448) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1187973) (lf 3219847) (lf 7674728341350577111096) (lf 1187973)) (node (lf 130854635831438) (lf 8486511174787770613804) (lf 130854635831438) (lf 130854635831438)) (node (lf 101553901350691461164236816) (lf 1022399588180606988) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856721) (lf 999906878945787918) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10134659219) (lf 1080962875676033076) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1080962874669400116) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288983) (lf 1022408385615937568) (lf 6510288983) (lf 6510288983)) (node (lf 16577650871) (lf 7674566193072293806102) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684894363) (lf 138547525812302) (lf 12684894363) (lf 12684894363)) (node (lf 16980091061) (lf 1144026463994495052) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976446263456) (lf 1044959920737026108) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195149) (lf 1153025968546758682) (lf 3195149) (lf 3195149))) (node (node (lf 11342766243) (lf 1135039056553410672) (lf 11342766243) (lf 11342766243)) (node (lf 5973286983) (lf 9298167937122211463254) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388457) (lf 1153029266142167052) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178833) (lf 7231970443788607258660) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 999917875672842278) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 9297969755648862617644) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 8486529214475047567450) (lf 5302231115) (lf 5302231115)) (node (lf 130857723248842) (lf 7674521152677973508110) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 13624369291) (lf 810742499852582956) (lf 999906882032795708) (lf 13624369291)) (node (lf 12282405043) (lf 8043600170231632674868) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 1022413881966198798) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 1153009475469443092) (lf 679987) (lf 679987))) (node (node (lf 5838921751) (lf 1035927978779656246) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1135007169977630774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 124809469263908) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 7969822184643240591382) (lf 2089087) (lf 2089087))) (node (node (lf 4228079639) (lf 1035947770123173978) (lf 4228079639) (lf 4228079639)) (node (lf 3825606689) (lf 9298167931624653324364) (lf 3825606689) (lf 3825606689)) (node (lf 134705812644005) (lf 140752723771472) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227941) (lf 999895885037305888) (lf 3227941) (lf 3227941)))) (node (node (node (lf 172037) (lf 3178857) (lf 8560136023695180660784) (lf 172037)) (node (lf 33538393350157) (lf 8412634126500250615852) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167947789) (lf 9298194964217533874272) (lf 5167947789) (lf 5167947789)) (node (lf 16980484325) (lf 999887087736193038) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961593089371192508422) (lf 1080958476085460997) (lf 8560181070686570725444) (lf 9961593089371192508422)) (node (lf 33538661720085) (lf 1008905279020580916) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1022418280415428628) (lf 1761367) (lf 1761367)) (node (lf 991349) (lf 7969840197942238478356) (lf 991349) (lf 991349))) (node (node (lf 3825410069) (lf 963882479503720524) (lf 3825410069) (lf 3825410069)) (node (lf 101717040857256) (lf 9371927874227233570870) (lf 101717040857256) (lf 101717040857256)) (node (lf 1024077) (lf 1022435874480783408) (lf 1024077) (lf 1024077)) (node (lf 1153061708313116862) (lf 1153030366324899862) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 11208532131) (lf 1135030260326170720) (lf 11208532131) (lf 11208532131)) (node (lf 6778626117) (lf 1008923970718318670) (lf 6778626117) (lf 6778626117)) (node (lf 131407143297191) (lf 6789077436038792790028) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359031) (lf 7674701306558673305632) (lf 3359031) (lf 3359031)))) (node (node (node (lf 204807) (lf 3424627) (lf 7231970454783723536440) (lf 204807)) (node (lf 12819243175) (lf 8855401020266358947884) (lf 12819243175) (lf 12819243175)) (node (lf 12322920481182758551566) (lf 9372081021903331885156) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718439) (lf 7231952417295469838350) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 963869285229969460) (lf 1044957172629045318) (lf 14026940559)) (node (lf 103915996881045) (lf 9371927873127721943092) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1044959918186889238) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 6789095455934860443670) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 1144026464598868044) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 9298239977124063477814) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401054597152) (lf 140752723574840) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3449251) (lf 7010555466210603302938) (lf 3449251) (lf 3449251))) (node (node (lf 6641602578041397330052) (lf 1080990361923141637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 131949449314382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 1153018271025725452) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195205) (lf 1153040262600785952) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253521) (lf 3441021) (lf 7674737348549831868472) (lf 1253521)) (node (lf 3288702993) (lf 8486529189186280128556) (lf 3288702993) (lf 3288702993)) (node (lf 132506252353737) (lf 1022408384273760268) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 999913476015652878) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403111059) (lf 1135006070465789957) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407757334) (lf 1144013269855305780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769431) (lf 1022420480244023328) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466033208) (lf 6789140491931134230550) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805747853) (lf 1008923973335646294) (lf 10805747853) (lf 10805747853)) (node (lf 8523341879) (lf 8486466156383682871372) (lf 8523341879) (lf 8523341879)) (node (lf 1859683) (lf 1022431477373730878) (lf 1859683) (lf 1859683)) (node (lf 3326221) (lf 999917874867535898) (lf 3326221) (lf 3326221))) (node (node (lf 12282290339) (lf 138547391594616) (lf 12282290339) (lf 12282290339)) (node (lf 7047028805) (lf 9371972927815693402198) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 1153035863212032012) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342673) (lf 1153030367264423972) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 7231952435987167510576) (lf 1204359)) (node (lf 11879653541) (lf 8043600165833586163756) (lf 11879653541) (lf 11879653541)) (node (lf 6107521035) (lf 9371972930014716657754) (lf 6107521035) (lf 6107521035)) (node (lf 7584194637) (lf 5903651735997144842254) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017446539126980612) (lf 918828890909671468) (lf 1153035866433257532) (lf 81000834017446539126980612)) (node (lf 1499315) (lf 819754096281436212) (lf 1499315) (lf 1499315)) (node (lf 5973368901) (lf 1022421578547707918) (lf 5973368901) (lf 5973368901)) (node (lf 2007251) (lf 6789194534027151147028) (lf 2007251) (lf 2007251))) (node (node (lf 118209782145171) (lf 1080963973643681799) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 8412679167994082541622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489179290) (lf 1022420480646676518) (lf 122060489179290) (lf 122060489179290)) (node (lf 1720444884832075838) (lf 999902481436082198) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1288063580436086798) (lf 119855693889626) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 1441185969377509408) (lf 1026932873280389196) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9003074085041039229092) (lf 127558584352872) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211559) (lf 7231952427191074488352) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1220741) (lf 3342697) (lf 999906881227489328) (lf 1220741)) (node (lf 103915728511141) (lf 9298077842039919706156) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 1135030259722158176) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 6789149494732342476814) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731791) (lf 94567060668460) (lf 1153035866970128452) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 1144013269854961716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419557713788950) (lf 1022431474555158548) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566517) (lf 999906879348441108) (lf 8389566517) (lf 8389566517))) (node (node (lf 5973155865) (lf 1026932874287022156) (lf 5973155865) (lf 5973155865)) (node (lf 101716906541208) (lf 9298167919530025418806) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202833862871) (lf 1022420481854636088) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358904033) (lf 999917874599100438) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1351717) (lf 1035953265466703877) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 1035947767908483150) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 6789095450437302304780) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277113) (lf 7674728328156437577760) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335897) (lf 3375481) (lf 8560136028093227171896) (lf 335897)) (node (lf 16040583345) (lf 8265123224305089069100) (lf 16040583345) (lf 16040583345)) (node (lf 53331750412365) (lf 1135033558257041510) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 999900281875922958) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 1008905281637974068) (lf 8560262142076933308496) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 9371954894725486215220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 1022418280818081818) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 999883789738131478) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698111123) (lf 125353251864654) (lf 14698111123) (lf 14698111123)) (node (lf 12685058221) (lf 9372080996614564446262) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 1022424880169648188) (lf 141302345490641) (lf 141302345490641)) (node (lf 3383707) (lf 7674674281662374150170) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113757855876) (lf 126452763656294) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 963880284776317062) (lf 1144052852273938510) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642281) (lf 7674674273965792755724) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 6789194542823244169252) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646745) (lf 3359103) (lf 1153035866164822072) (lf 1646745)) (node (lf 11216124826914660876304) (lf 9371972904725949218860) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080978823225868432) (lf 1022421578413490188) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419117745) (lf 140752387686414) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161240211) (lf 1144013270325116980) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 8265060179407863906358) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901657) (lf 1022431475360464928) (lf 8120901657) (lf 8120901657)) (node (lf 1040507) (lf 1153012774138593302) (lf 1040507) (lf 1040507))) (node (node (lf 87971266199692) (lf 1080981567373705302) (lf 87971266199692) (lf 87971266199692)) (node (lf 17114325175) (lf 9371909871923351961676) (lf 17114325175) (lf 17114325175)) (node (lf 811043) (lf 1022431477776384068) (lf 811043) (lf 811043)) (node (lf 3195157) (lf 6789140497428692369440) (lf 3195157) (lf 3195157))) (node (node (lf 8486322021408760414342) (lf 139647037456504) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512069) (lf 1080981566367072342) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 1153049057351761932) (lf 893027) (lf 893027)) (node (lf 3424599) (lf 6936768496512700645414) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 1153022670817132582) (lf 548869)) (node (lf 7046766631) (lf 7896017206044386557996) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 9372081014206750490710) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 5682272792713718054926) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812045835) (lf 3506559) (lf 140752388030520) (lf 1812045835)) (node (lf 1080961228892078224) (lf 9372026947921477763116) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 712787) (lf 1044959917515800588) (lf 712787) (lf 712787)) (node (lf 9445818464106941382832) (lf 6493974571253223391252) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12147957909) (lf 963870384875814966) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669463) (lf 9298077847537477845046) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905540248) (lf 1022408385884373028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304224719085) (lf 999895884366217238) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2214813719) (lf 1144031962157006934) (lf 2214813719) (lf 2214813719)) (node (lf 4228358177) (lf 981896877006602316) (lf 4228358177) (lf 4228358177)) (node (lf 1876069) (lf 1022431477910601798) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 8560036935707285307424) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3457381) (lf 1153022671488221232) (lf 1597579)) (node (lf 15637881001) (lf 819749698234925100) (lf 15637881001) (lf 15637881001)) (node (lf 14698504331) (lf 1080983765390327898) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 999883789201260558) (lf 8389501005) (lf 8389501005))) (node (node (lf 11611021453) (lf 981879282806915079) (lf 1153029269497610302) (lf 11611021453)) (node (lf 1482805) (lf 8265060178308352278580) (lf 1482805) (lf 1482805)) (node (lf 729157) (lf 124809469083662) (lf 729157) (lf 729157)) (node (lf 1859795) (lf 7010591491709087449108) (lf 1859795) (lf 1859795))) (node (node (lf 963870385950048390) (lf 1135007170581987382) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639541) (lf 9371909859828724056118) (lf 8120639541) (lf 8120639541)) (node (lf 8389402715) (lf 140752723427366) (lf 8389402715) (lf 8389402715)) (node (lf 141304358887615) (lf 1153025968278323222) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 794657) (lf 1144034161180262490) (lf 794657) (lf 794657)) (node (lf 13624713411) (lf 9298194953222417596492) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 6789041407241773760524) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 8560118000500578123808) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3408241) (lf 999913478297354288) (lf 188423)) (node (lf 130304007577741) (lf 1026915279751987244) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697804) (lf 9298194966416557129828) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584211023) (lf 7969741115451901263886) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 1144008871808172039) (lf 7969930297422576746566) (lf 5435957261)) (node (lf 99517816152213) (lf 9298122882434240004148) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 1022405086409916438) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 1153035863748902932) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780629) (lf 112158239719429) (lf 10805780629) (lf 10805780629)) (node (lf 12752224434) (lf 9298185933928534933558) (lf 12752224434) (lf 12752224434)) (node (lf 139653010940118) (lf 1022424879901212728) (lf 139653010940118) (lf 139653010940118)) (node (lf 141304291786976) (lf 6789122479731647971354) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 99517145063587) (lf 125353252028516) (lf 99517145063587) (lf 99517145063587)) (node (lf 1630279) (lf 123153356161102) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 7674566187574735667212) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375425) (lf 999907979665391648) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1253511) (lf 3506553) (lf 7969849224932702535736) (lf 1253511)) (node (lf 104465417158798) (lf 9298140892434703007788) (lf 104465417158798) (lf 104465417158798)) (node (lf 101553310987325458780586000) (lf 9372081028500401651824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074417) (lf 7674701296663068655630) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812111379) (lf 1035926879268028468) (lf 140752388292696) (lf 1812111379)) (node (lf 31339772796967) (lf 8855473082258443518004) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 1022435873004388378) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783927) (lf 6789122477532624715798) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111115) (lf 131950455947342) (lf 14698111115) (lf 14698111115)) (node (lf 2072765) (lf 1080976068271784012) (lf 2072765) (lf 2072765)) (node (lf 141302345441441) (lf 1022435875286089788) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293449) (lf 1153024869035114522) (lf 3293449) (lf 3293449))) (node (node (lf 10847144904496058220550) (lf 131950321795184) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 981902374564741206) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 1153025967607234572) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440975) (lf 7231952429390097743908) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 1153030367398641702) (lf 286739)) (node (lf 3825606697) (lf 8486313016404165951532) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 1008926171352268890) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 6789077437138304417806) (lf 1958115) (lf 1958115))) (node (node (lf 13624254603) (lf 126452897726469) (lf 8560145037491505184828) (lf 13624254603)) (node (lf 3691405347) (lf 7527091336166825705524) (lf 3691405347) (lf 3691405347)) (node (lf 14698602707) (lf 1022405085873045518) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 7969714097152671875092) (lf 958515) (lf 958515))) (node (node (lf 5838675991) (lf 1026920779524898870) (lf 5838675991) (lf 5838675991)) (node (lf 135802505322663) (lf 1026920777310126134) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866572952) (lf 1022420480512458788) (lf 123159866572952) (lf 123159866572952)) (node (lf 140754468896956) (lf 7231952421693516349462) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 4228128791) (lf 1026940570868416602) (lf 4228128791) (lf 4228128791)) (node (lf 4094107697) (lf 8486511192379956658252) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076771388835266596) (lf 1022435876628267088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490079) (lf 7010555469509138186272) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7674692308155511570480) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 7896125292435443646508) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 1144034160576233562) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517101) (lf 7010483402019495477262) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 1035922479140667397) (lf 1153040264614051902) (lf 1171471)) (node (lf 33538930286629) (lf 9298077846437966217268) (lf 33538930286629) (lf 33538930286629)) (node (lf 565269) (lf 1022405086275698708) (lf 565269) (lf 565269)) (node (lf 2007157) (lf 8560117993903508357140) (lf 2007157) (lf 2007157))) (node (node (lf 3825410071) (lf 1144014369366392839) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974313) (lf 8855419040162426601526) (lf 101717107974313) (lf 101717107974313)) (node (lf 794701) (lf 1022424879364341808) (lf 794701) (lf 794701)) (node (lf 1153061708850118878) (lf 7674737329858134196246) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2617548835) (lf 1080987064931844192) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1135019264605880396) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 7969660049559096819724) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424565) (lf 999902482107170848) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3506545) (lf 140752387964976) (lf 1237127)) (node (lf 1062946280693858444) (lf 8043744281021662281772) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523106831) (lf 9372026978707803340900) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 1153018271159943182) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956877) (lf 918833288956182580) (lf 999917877820325958) (lf 9731956877)) (node (lf 101716973625493) (lf 8855419039062914973748) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1022424877619511318) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 1153049057888632852) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 1135019265209892940) (lf 14563942553) (lf 14563942553)) (node (lf 12752142490) (lf 9298194941127789690934) (lf 12752142490) (lf 12752142490)) (node (lf 6510288929) (lf 972878682836893752) (lf 6510288929) (lf 6510288929)) (node (lf 3260675) (lf 999887088541499418) (lf 3260675) (lf 3260675))) (node (node (lf 99517413531813) (lf 1135032459483644004) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834057990211) (lf 126451891093582) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500754985) (lf 6789194529629104635916) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 1153035864554209312) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3375485) (lf 7969876246530466807864) (lf 1253509)) (node (lf 130854635749518) (lf 1008900882584829996) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085556937) (lf 1022401787203895308) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856689) (lf 1153029266276384782) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403094675) (lf 98964972961844) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 9298239976024551850036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401673) (lf 1022413883174158368) (lf 5973401673) (lf 5973401673)) (node (lf 66527500640313) (lf 7969714098252183502870) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403094669) (lf 139647037456462) (lf 10403094669) (lf 10403094669)) (node (lf 16980091053) (lf 8043744298613848326220) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564909216) (lf 140750105632828) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244301) (lf 1153030366593335322) (lf 3244301) (lf 3244301))) (node (node (lf 12282306727) (lf 1144046255673950320) (lf 12282306727) (lf 12282306727)) (node (lf 7047028807) (lf 9371954913417183887446) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 999907978323214348) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211601) (lf 999902482375606308) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 1153040263003439142) (lf 1138821)) (node (lf 11879653543) (lf 9371756731943835041836) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 8855464095949909688410) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 7969669057857863204878) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 810742499986800684) (lf 1153029269363392572) (lf 1155085)) (node (lf 1482931) (lf 8264961099116549947444) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 1022418280012775438) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 6493992585651732906004) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546404981246148614) (lf 1035927978913873974) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 1144014369366589494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 1044959919126413348) (lf 122610245001371) (lf 122610245001371)) (node (lf 1720444884832141422) (lf 999900282412793878) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 4228079631) (lf 1080983764853276677) (lf 4228079631) (lf 4228079631)) (node (lf 1441185969646010416) (lf 9371954907919625748556) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 128108474179749) (lf 124809469689944) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260709) (lf 1153018272367902752) (lf 3260709) (lf 3260709)))) (node (node (node (lf 303109) (lf 3211625) (lf 1153024870511509552) (lf 303109)) (node (lf 33538124849165) (lf 8486421102795223040044) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 1080987063925211232) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 1153009475066789902) (lf 15906676941) (lf 15906676941))) (node (node (lf 79174434898054) (lf 1080958477495304236) (lf 1153030369411907652) (lf 79174434898054)) (node (lf 93091568025198314593337380) (lf 1026919677798498356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106587159) (lf 846758100450377748) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131061) (lf 999902481301864468) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893717) (lf 981896878013235276) (lf 5972893717) (lf 5972893717)) (node (lf 101717040857240) (lf 8412724203990356328502) (lf 101717040857240) (lf 101717040857240)) (node (lf 1567320846489043020) (lf 1044959919931719728) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 1148553160883421374) (lf 7969930271034297679894) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013838499) (lf 1135030260460388448) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1135024762163740750) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 7231799293808627335180) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408183) (lf 999903581618815008) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204805) (lf 3506547) (lf 7674692312553558081592) (lf 204805)) (node (lf 11879637135) (lf 963864886311043116) (lf 11879637135) (lf 11879637135)) (node (lf 12322920481182758518798) (lf 1080990362460094566) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1958119) (lf 7305739393590442262542) (lf 1958119) (lf 1958119))) (node (node (lf 10805715085) (lf 963869285364187188) (lf 140752388145222) (lf 10805715085)) (node (lf 134702322458773) (lf 8855446060660679245876) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 140752723296278) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 7010456384819777716246) (lf 8523800679) (lf 8523800679))) (node (node (lf 6107127827) (lf 117656804573262) (lf 6107127827) (lf 6107127827)) (node (lf 8389107757) (lf 9372026953419035902006) (lf 8389107757) (lf 8389107757)) (node (lf 123710025179345) (lf 140749837393976) (lf 123710025179345) (lf 123710025179345)) (node (lf 3482023) (lf 1153018271965249562) (lf 3482023) (lf 3482023))) (node (node (lf 8412490009117514285188) (lf 1080990363332509798) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 1135039055815114830) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 6936804511016068513804) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227973) (lf 140752387833888) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1384593) (lf 3473789) (lf 999907981276004408) (lf 1384593)) (node (lf 7583703085) (lf 8855464070661142249516) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353681) (lf 1022413881831981068) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 1153035863346249742) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013723795) (lf 1135006071070359604) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 9372080995515052818484) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882121) (lf 1022421579755667488) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643491687329514818043960) (lf 6789149499130388987926) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12684894357) (lf 1026938369496236039) (lf 12684894357) (lf 12684894357)) (node (lf 1040447) (lf 8855401037858544992332) (lf 1040447) (lf 1040447)) (node (lf 827491) (lf 1022435875420307518) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 1153040262198132762) (lf 3162383) (lf 3162383))) (node (node (lf 15503515811) (lf 138546787581959) (lf 15503515811) (lf 15503515811)) (node (lf 5973352521) (lf 1035945570093285462) (lf 5973352521) (lf 5973352521)) (node (lf 1080992019110232232) (lf 999917873928011788) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3424597) (lf 1153035864822644772) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 7674674293757002055728) (lf 1335431)) (node (lf 12416524453) (lf 8264961094718503436332) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 8855473103149164445786) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 6789095451536813932558) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797121270128132100) (lf 918828891043889196) (lf 999917877149237308) (lf 9887797121270128132100)) (node (lf 12282388643) (lf 9297978767246163886132) (lf 12282388643) (lf 12282388643)) (node (lf 5973368853) (lf 1022424877082640398) (lf 5973368853) (lf 5973368853)) (node (lf 2007219) (lf 6936768486617095995412) (lf 2007219) (lf 2007219))) (node (node (lf 819738705199775878) (lf 1080963975187660854) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1515577) (lf 8486466144289054965814) (lf 1515577) (lf 1515577)) (node (lf 120410617757850) (lf 1022424878693253158) (lf 120410617757850) (lf 120410617757850)) (node (lf 14093884496544902529086) (lf 1153024868766679062) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1288063580033433614) (lf 119855828107354) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1441184869865881632) (lf 9298185946023162839116) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 8707908163813707907236) (lf 17181728990) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309863) (lf 7305739403486046912544) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3359083) (lf 1153029268558086192) (lf 1351813)) (node (lf 97318390243469) (lf 9371864818334892130348) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1144037459111116896) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 7010510423617259749390) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473615) (lf 1135001672419213317) (lf 999917877686108228) (lf 3288473615)) (node (lf 93091568025198314593222676) (lf 8043744285419708792884) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104419557713690646) (lf 1022435872601735188) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 958565) (lf 1153029266679037972) (lf 958565) (lf 958565))) (node (node (lf 10268893333) (lf 1035940071326973957) (lf 10268893333) (lf 10268893333)) (node (lf 12819341491) (lf 9371954895824997842998) (lf 12819341491) (lf 12819341491)) (node (lf 140202699612375) (lf 846777893270290488) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224686305) (lf 1153040261929697302) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 55528894341157) (lf 1035953267547095140) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 1080983764853276750) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 6051252709085342334988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326265) (lf 999906880153747488) (lf 3326265) (lf 3326265)))) (node (node (node (lf 598041) (lf 3408249) (lf 1153024871048380472) (lf 598041)) (node (lf 16040468623) (lf 8412697176895033917484) (lf 16040468623) (lf 16040468623)) (node (lf 62127843434573) (lf 1144040757646000230) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 8560117990604973473806) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14027071633) (lf 1026919677798285317) (lf 1153040265822011472) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 8486529193584326639668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 846761398985261082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 8559982887014198624278) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269899) (lf 125353386082382) (lf 1269899) (lf 1269899)) (node (lf 1548469) (lf 963882476215320652) (lf 1548469) (lf 1548469)) (node (lf 123710025113761) (lf 891816086956720188) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178761) (lf 7969822186842263846938) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 126452897874022) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 8265123247394833252438) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807456308923179341512744) (lf 7969822179145682452492) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211591) (lf 6936768495413189017636) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646761) (lf 3383707) (lf 999917876880801848) (lf 1646761)) (node (lf 16174686381) (lf 8855473077860397006892) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898653840) (lf 1022424876948422668) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 9445818464107210014928) (lf 1153049057485979662) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7748434236364146507923) (lf 1144013270459334708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 8412634131997808754742) (lf 105015777091735) (lf 105015777091735)) (node (lf 103972048137830297584074776) (lf 1022435873407041568) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007707) (lf 6789194535126662774806) (lf 1007707) (lf 1007707))) (node (node (lf 103364831690900) (lf 117655797940229) (lf 103364831690900) (lf 103364831690900)) (node (lf 2089151) (lf 8265123241897275113548) (lf 2089151) (lf 2089151)) (node (lf 1876195) (lf 1022435875822960708) (lf 1876195) (lf 1876195)) (node (lf 3227925) (lf 7305649331493499338784) (lf 3227925) (lf 3227925))) (node (node (lf 1384489) (lf 1144052852743716988) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 9298239994716249522262) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 5903624714399380570126) (lf 893003) (lf 893003)) (node (lf 3473751) (lf 8560081975002093977638) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 155655) (lf 3342681) (lf 1153024869840420902) (lf 155655)) (node (lf 3288670245) (lf 8043591158634331406380) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 8412724223781565628506) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 5903633721598635327502) (lf 1958125) (lf 1958125))) (node (node (lf 1812062219) (lf 3539327) (lf 1153049060304551992) (lf 1812062219)) (node (lf 1466419) (lf 1135001672419835948) (lf 1466419) (lf 1466419)) (node (lf 745555) (lf 1022398488803180558) (lf 745555) (lf 745555)) (node (lf 9445818463007429755056) (lf 6789122476433113088020) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 810731505810817156) (lf 981884783251111990) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841239) (lf 9371864823832450269238) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159866687640) (lf 1022413883442593828) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304224719037) (lf 1153018271696814102) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214813711) (lf 1008926172224684122) (lf 2214813711) (lf 2214813711)) (node (lf 4228325425) (lf 9298140910026889052236) (lf 4228325425) (lf 4228325425)) (node (lf 57731139018789) (lf 1022435875957178438) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211543) (lf 1153012774809681952) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3539301) (lf 7010609521500759752752) (lf 1335443)) (node (lf 8560118009301034123428) (lf 9297978762848117375020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 981896882577490058) (lf 9298239996915272777818) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389500973) (lf 1153006176531857422) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758505101) (lf 981879285827190828) (lf 1153030369009254462) (lf 13758505101)) (node (lf 33538930286643) (lf 8412634130898297126964) (lf 33538930286643) (lf 33538930286643)) (node (lf 958553) (lf 1044959917650018318) (lf 958553) (lf 958553)) (node (lf 1859763) (lf 7231952420594004721684) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 1135007170716205110) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 8265123229802647207990) (lf 8120639529) (lf 8120639529)) (node (lf 745549) (lf 1022418282294476848) (lf 745549) (lf 745549)) (node (lf 141304358756543) (lf 7674728322658879438870) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 15100813465) (lf 1026943869403299936) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 1080976068808933452) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 7674485122781442850828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277107) (lf 1153022670414479392) (lf 3277107) (lf 3277107)))) (node (node (node (lf 319495) (lf 3441009) (lf 1153035865627951152) (lf 319495)) (node (lf 103915460010125) (lf 1080958476085739564) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 9371981942711529554020) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 1153012773601722382) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 1144008872412823596) (lf 999913479773749318) (lf 3288604689)) (node (lf 103916265447589) (lf 9371909858729212428340) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653084887) (lf 828744801452490774) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443547829) (lf 1153040261795479572) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 112159112495180) (lf 12416393365) (lf 12416393365)) (node (lf 104466222563482) (lf 9371972910223507357750) (lf 104466222563482) (lf 104466222563482)) (node (lf 139652943790294) (lf 1022431476971077688) (lf 139652943790294) (lf 139652943790294)) (node (lf 141304157569248) (lf 7010483408616565243930) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 99517413499043) (lf 125352379449351) (lf 99517413499043) (lf 99517413499043)) (node (lf 47834058006599) (lf 1135030259721961550) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 1153009474932572172) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 8560181050895361425440) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1384583) (lf 3539321) (lf 999903583229427768) (lf 1384583)) (node (lf 130854635831462) (lf 9371927868729675431980) (lf 130854635831462) (lf 130854635831462)) (node (lf 101553901283135817486237712) (lf 1144052852273938552) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363537) (lf 999903580410855438) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3422724115) (lf 1035926879402246196) (lf 1153049062452035672) (lf 3422724115)) (node (lf 34638441930791) (lf 1035926878395613236) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 1044959918455324698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 7010483406417541988374) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805797013) (lf 8926462030) (lf 10805797013) (lf 10805797013)) (node (lf 12685058221) (lf 112158239735884) (lf 12685058221) (lf 12685058221)) (node (lf 141302345375905) (lf 122058407960636) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326217) (lf 999903581216161818) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120682653817520134) (lf 131950456012912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 9298140915524447191126) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404841) (lf 7969876222341210996748) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457359) (lf 1153022670682914852) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 999913477626265638) (lf 548883)) (node (lf 7046832169) (lf 8855247897879028072492) (lf 7046832169) (lf 7046832169)) (node (lf 8560262142083443769540) (lf 9298167939321234718810) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958091) (lf 7010438366023221690382) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 131950455947269) (lf 1153025970828460092) (lf 10403045515)) (node (lf 3691405331) (lf 819754093462863924) (lf 3691405331) (lf 3691405331)) (node (lf 14430134467) (lf 1022407284896333838) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 999887088138846228) (lf 974947) (lf 974947))) (node (node (lf 3691175955) (lf 1026920779659116598) (lf 3691175955) (lf 3691175955)) (node (lf 135801968320663) (lf 1080963973643878454) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 1022424878559035428) (lf 1794139) (lf 1794139)) (node (lf 140754468831420) (lf 7305739397988488773654) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 4228128783) (lf 1035947767908483077) (lf 4228128783) (lf 4228128783)) (node (lf 4094107681) (lf 8855446073854818779212) (lf 4094107681) (lf 4094107681)) (node (lf 130307766132933) (lf 124809469624400) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178789) (lf 7674638256163890004000) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3457383) (lf 7969840213335401267248) (lf 1089541)) (node (lf 33538393350181) (lf 8043699245025388494892) (lf 33538393350181) (lf 33538393350181)) (node (lf 7315529805) (lf 9372081016405773746266) (lf 7315529805) (lf 7315529805)) (node (lf 16175177933) (lf 7305631307199385174030) (lf 16175177933) (lf 16175177933))) (node (node (lf 5301739535) (lf 1035922481221517356) (lf 140752388079678) (lf 5301739535)) (node (lf 33538930286613) (lf 9371864822732938641460) (lf 33538930286613) (lf 33538930286613)) (node (lf 958485) (lf 1022407285298987028) (lf 958485) (lf 958485)) (node (lf 8389599349) (lf 1153022669609173012) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893719) (lf 1144014369970962486) (lf 5972893719) (lf 5972893719)) (node (lf 101717107974297) (lf 981884782378696758) (lf 101717107974297) (lf 101717107974297)) (node (lf 1024097) (lf 1022425978875985968) (lf 1024097) (lf 1024097)) (node (lf 1153061708850118846) (lf 7969885235038023893014) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2886000675) (lf 123154228772960) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1144026463994839116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 999880490532110348) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473717) (lf 8560136014899087638560) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3359091) (lf 1153049059767681072) (lf 1368199)) (node (lf 1062952877965025420) (lf 8265105209906579554348) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028331806735) (lf 1135032458745413732) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114734831) (lf 6936804512115580141582) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805715087) (lf 918833289090400308) (lf 8560262136579375169606) (lf 10805715087)) (node (lf 134702591025317) (lf 981883682867068980) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976631495) (lf 1022431474689376278) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147495) (lf 5903651740395191353366) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 1135019265344110668) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 9371981917422762115126) (lf 1548349) (lf 1548349)) (node (lf 6510223393) (lf 1044959920468590648) (lf 6510223393) (lf 6510223393)) (node (lf 3293443) (lf 1153009475872096282) (lf 3293443) (lf 3293443))) (node (node (lf 125905692598437) (lf 1144039658604183652) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630151012419) (lf 1135033558256894030) (lf 56630151012419) (lf 56630151012419)) (node (lf 66528037642341) (lf 6936768482219049484300) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490115) (lf 999917875270189088) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1384581) (lf 3391869) (lf 999906881764360248) (lf 1384581)) (node (lf 1450033) (lf 9298167914032467279916) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 1022405085738827788) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347153) (lf 999907978457432078) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013707411) (lf 98964099989511) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 9372026952319524274228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901719) (lf 1022418281220735008) (lf 8120901719) (lf 8120901719)) (node (lf 13872496543863466164312) (lf 999887088273063958) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12684845205) (lf 981902375571374166) (lf 12684845205) (lf 12684845205)) (node (lf 1564735) (lf 8265105227498765598796) (lf 1564735) (lf 1564735)) (node (lf 1153045214564843680) (lf 140752723607612) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260685) (lf 999913476820959258) (lf 3260685) (lf 3260685))) (node (node (lf 15503532199) (lf 1144046255808168048) (lf 15503532199) (lf 15503532199)) (node (lf 5436416069) (lf 8855464093750886432854) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110461608) (lf 1153030365653811212) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244369) (lf 1153024869706203172) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 6936804530807277813808) (lf 1204357)) (node (lf 12416524455) (lf 7527091331768779194412) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 1026940569861783642) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 999881590177972238) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887652990688889487364) (lf 819749699107340332) (lf 999907981544439868) (lf 9887652990688889487364)) (node (lf 12148170915) (lf 8412535051706494795828) (lf 12148170915) (lf 12148170915)) (node (lf 981902380672499858) (lf 846754801915494414) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023669) (lf 6936714443421567451156) (lf 2023669) (lf 2023669))) (node (node (lf 100615582834835) (lf 1080963973643681797) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 8043744286519220420662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489244874) (lf 140752723410980) (lf 122060489244874) (lf 122060489244874)) (node (lf 14093884496544902529086) (lf 8560117995003019984918) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228046863) (lf 1080983766262743130) (lf 4228046863) (lf 4228046863)) (node (lf 1441185969646010400) (lf 8486529206778466173004) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 134705543946405) (lf 1044959922616074328) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309861) (lf 6936804522011184791584) (lf 3309861) (lf 3309861)))) (node (node (node (lf 565253) (lf 3260777) (lf 7969849220534656024624) (lf 565253)) (node (lf 90671650296583557193433100) (lf 8855355984270085161004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 9298240000213807661152) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 6789140487533087719438) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 1080958477629521964) (lf 7969930296323065118788) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 98964100202548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1022420479438716948) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 1153024868632461332) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825475609) (lf 1008918475777507404) (lf 3825475609) (lf 3825475609)) (node (lf 833265998702641304) (lf 8855446061760190873654) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025195735) (lf 140752723509296) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304359002353) (lf 999913476552523798) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12013854883) (lf 1144037459580928096) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 1144031961552699470) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 999881590043754508) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 1153025968949411872) (lf 3424567) (lf 3424567)))) (node (node (node (lf 204817) (lf 3539315) (lf 7969840217733447778360) (lf 204817)) (node (lf 16040468647) (lf 9298122878036193493036) (lf 16040468647) (lf 16040468647)) (node (lf 12322920480632667160590) (lf 9298240003512342544486) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2089199) (lf 7674674275065304383502) (lf 2089199) (lf 2089199))) (node (node (lf 11879456909) (lf 981883683739484212) (lf 1153049061244076102) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 1008905280631341108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 1022405086678351898) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 7305604289999667413014) (lf 8523800663) (lf 8523800663))) (node (node (lf 6107127819) (lf 119855827861582) (lf 6107127819) (lf 6107127819)) (node (lf 68723570810925) (lf 1135007169977974838) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490649) (lf 855787289937690684) (lf 141302345490649) (lf 141302345490649)) (node (lf 3514795) (lf 6936804518712649908250) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 1080990363466727526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848774) (lf 1144046255204073550) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738601) (lf 7010591487311040937996) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293509) (lf 1153049058693939232) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646737) (lf 3506557) (lf 1153030368606601272) (lf 1646737)) (node (lf 62125695672337) (lf 1026915281094344748) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898653896) (lf 1022418279878557708) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419314353) (lf 999917874062229518) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161207443) (lf 1135006070465789959) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 7896125297933001785398) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882073) (lf 1022424878290599968) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496542763149099064) (lf 7305658333195195957270) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12684894349) (lf 1026938371845161046) (lf 12684894349) (lf 12684894349)) (node (lf 8523341879) (lf 963882478497087564) (lf 8523341879) (lf 8523341879)) (node (lf 843875) (lf 1044959920871243838) (lf 843875) (lf 843875)) (node (lf 3211535) (lf 140752387784730) (lf 3211535) (lf 3211535))) (node (node (lf 127005875298467) (lf 138547525812344) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047094345) (lf 9298194958719975735382) (lf 7047094345) (lf 7047094345)) (node (lf 1080992018976014504) (lf 1153040261258608652) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3359063) (lf 1153049058962374692) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3375461) (lf 7969822198936891752496) (lf 1597575)) (node (lf 15637749925) (lf 8412535047308448284716) (lf 15637749925) (lf 15637749925)) (node (lf 14698520779) (lf 1035947769116541018) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 7010456380421731205134) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797121270329483268) (lf 94567060324396) (lf 1153040264479834172) (lf 9887797121270329483268)) (node (lf 12282388627) (lf 9371765743541136310324) (lf 12282388627) (lf 12282388627)) (node (lf 680005) (lf 1022425976594284558) (lf 680005) (lf 680005)) (node (lf 2023651) (lf 7010555462912068419604) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 100064484589622) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655861) (lf 8855401025763917086774) (lf 3825655861) (lf 3825655861)) (node (lf 999919527894007962) (lf 1022425978204897318) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 141304358953183) (lf 7674701301061115166742) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1318945) (lf 1135026961791287386) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 9371972922318135263308) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 140753059471464) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326247) (lf 7674674284960909033504) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1613957) (lf 3457387) (lf 999907980739133488) (lf 1613957)) (node (lf 130304007577765) (lf 963864884029276204) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697860) (lf 9372081019704308629600) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 7231871352502177021966) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 1135001673023848492) (lf 1153040265016705092) (lf 5435957263)) (node (lf 101716973740197) (lf 8265105214304626065460) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419007622332438) (lf 1044959918052671508) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564533) (lf 999907978860085268) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780631) (lf 1035940073541779532) (lf 10805780631) (lf 10805780631)) (node (lf 12819341467) (lf 8486529194683838267446) (lf 12819341467) (lf 12819341467)) (node (lf 123160269373654) (lf 855785090914435128) (lf 123160269373654) (lf 123160269373654)) (node (lf 141304291885296) (lf 140752387751958) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 88253503491431971867082756) (lf 1035953267681312868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 119854821228622) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 6493974566855176880140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244349) (lf 8560172043696106668064) (lf 3244349) (lf 3244349)))) (node (node (node (lf 598057) (lf 3424633) (lf 7231979461982978293816) (lf 598057)) (node (lf 12819161231) (lf 8486484153190006341676) (lf 12819161231) (lf 12819161231)) (node (lf 44535523155985) (lf 9372081023002843512934) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992432) (lf 1153022669206519822) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027202705) (lf 1026919680013271092) (lf 1044957173300133968) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 8855464075059188760628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 1022420479841370138) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 1153006177068728342) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 126452763508814) (lf 14698111115) (lf 14698111115)) (node (lf 16980091061) (lf 981896874993238092) (lf 16980091061) (lf 16980091061)) (node (lf 141302345490593) (lf 936852083230507068) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211529) (lf 999900282681229338) (lf 3211529) (lf 3211529))) (node (node (lf 56628540153895) (lf 1135033558256893957) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466154191170060422) (lf 8412697199984778100822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 999900281741705228) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260743) (lf 7231916400593078714404) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7379454317793767374980) (lf 3408255) (lf 8560262128882793775160) (lf 7379454317793767374980)) (node (lf 16174686377) (lf 9298194935630231552044) (lf 16174686377) (lf 16174686377)) (node (lf 1080987069898621072) (lf 1022425976460066828) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107210014896) (lf 7674521155976508391444) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220629) (lf 918834388467810358) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 8486421108292781178934) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 124809469231136) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 6936768487716607623190) (lf 2072701) (lf 2072701))) (node (node (lf 103364831690892) (lf 117656804851798) (lf 103364831690892) (lf 103364831690892)) (node (lf 17114325175) (lf 8412697194487219961932) (lf 17114325175) (lf 17114325175)) (node (lf 1892579) (lf 124809469526084) (lf 1892579) (lf 1892579)) (node (lf 3277077) (lf 8560027928508030550048) (lf 3277077) (lf 3277077))) (node (node (lf 2751782949) (lf 1144052852877934716) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 9372026971011221946454) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 6789068429939049660430) (lf 892971) (lf 892971)) (node (lf 3490135) (lf 1153018272770555942) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155659) (lf 3359067) (lf 1153025969352065062) (lf 155659)) (node (lf 3825541157) (lf 8264952087519248678956) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 8486511200076538052698) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 6124994650483552600078) (lf 1941731) (lf 1941731))) (node (node (lf 9597722763) (lf 100064618266629) (lf 7674701321951836094524) (lf 9597722763)) (node (lf 3691421747) (lf 1144008871808794668) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1022399588314824718) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 7305631310497920057364) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 981884783385329718) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 981884780365332534) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374549144) (lf 1022418281489170468) (lf 119311374549144) (lf 119311374549144)) (node (lf 140754468897004) (lf 6936804516513626652694) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 4228128795) (lf 1008926172358901850) (lf 4228128795) (lf 4228128795)) (node (lf 4228325409) (lf 9371927886321861476428) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076773038304280644) (lf 124809469542470) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 6789194540624220913696) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3359079) (lf 7231970450385677025328) (lf 1597587)) (node (lf 1417261) (lf 9371765739143089799212) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9372026973210245202010) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 6493974567954688507918) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758734477) (lf 1026915281966759980) (lf 1153035866567475262) (lf 13758734477)) (node (lf 31339638579237) (lf 8855355988668131672116) (lf 31339638579237) (lf 31339638579237)) (node (lf 729109) (lf 140752723230734) (lf 729109) (lf 729109)) (node (lf 1728691) (lf 7969822183543728963604) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 1144014369366392837) (lf 1677910037) (lf 1677910037)) (node (lf 8120639513) (lf 8412697182392592056374) (lf 8120639513) (lf 8120639513)) (node (lf 1024091) (lf 846773493613166640) (lf 1024091) (lf 1024091)) (node (lf 140204310257855) (lf 999906879482658838) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15100813457) (lf 1035951066443415557) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 9298239989218691383372) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1152999579327774732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 7010609512704666730528) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3457393) (lf 999917876343930928) (lf 581639)) (node (lf 846773498580074636) (lf 1135001672419491884) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1062963875027648652) (lf 1080989262948466788) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927759) (lf 6936768483318561112078) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 819754097153851444) (lf 8560226107782356140102) (lf 5436088337)) (node (lf 103916265447573) (lf 8265123228703135580212) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 846759199962005526) (lf 122610110881943) (lf 122610110881943)) (node (lf 138554908639412) (lf 1044957169273602068) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14563877013) (lf 112158239719431) (lf 14563877013) (lf 14563877013)) (node (lf 12752224410) (lf 8855473083357955145782) (lf 12752224410) (lf 12752224410)) (node (lf 1843297) (lf 972878681226281016) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7305631313796454940698) (lf 3162371) (lf 3162371))) (node (node (lf 125905692565667) (lf 125353386246244) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 125352379449422) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243913) (lf 6789140486433576091660) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440961) (lf 1153030366995988512) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1646727) (lf 3187075) (lf 1153025970560024632) (lf 1646727)) (node (lf 130853696225422) (lf 8412724198492798189612) (lf 130853696225422) (lf 130853696225422)) (node (lf 101553901350691461298454544) (lf 1022395190134030348) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507191877809) (lf 1153025967741452302) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 1080962875541815348) (lf 140753059430504) (lf 1812127763)) (node (lf 31339772698647) (lf 9298194940028278063156) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1022407286104293408) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7305631311597431685142) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805797005) (lf 9060679758) (lf 10805797005) (lf 10805797005)) (node (lf 139100905971885) (lf 1135019264605536332) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564909264) (lf 1044938474623098940) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178765) (lf 8560145018799807512602) (lf 3178765) (lf 3178765))) (node (node (lf 10847144912192706764806) (lf 1135039056419192944) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436416071) (lf 8855446079352376918102) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 999906878811570188) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490127) (lf 7010609514903689986084) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 1153035864956862502) (lf 548899)) (node (lf 7046897705) (lf 810742498980167724) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 9371954915616207143002) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 7305586271203111387150) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 138547525812229) (lf 7969876248729490063420) (lf 13624270987)) (node (lf 11289650596080848748562) (lf 7896026217641687826484) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 14430134419) (lf 1022408384407977998) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 8560009907512451268628) (lf 974899) (lf 974899))) (node (node (lf 5838659603) (lf 1035927976698888197) (lf 5838659603) (lf 5838659603)) (node (lf 7010591510958326464662) (lf 100063611830326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388194831515674) (lf 1022435873675477028) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 139104597409980) (lf 7674674279463350894614) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1812127759) (lf 1035947769988956250) (lf 1812127759) (lf 1812127759)) (node (lf 4094042145) (lf 1008918474770874444) (lf 4094042145) (lf 4094042145)) (node (lf 134705812644037) (lf 1044959922079203408) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195173) (lf 7969786161343779700768) (lf 3195173) (lf 3195173)))) (node (node (node (lf 106501) (lf 3506535) (lf 999902483180912688) (lf 106501)) (node (lf 26941055082509) (lf 8265060173910305767468) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448781) (lf 1026943868396666976) (lf 5436448781) (lf 5436448781)) (node (lf 16175177901) (lf 7674566188674247294990) (lf 16175177901) (lf 16175177901))) (node (node (lf 5301723147) (lf 1035922481355735084) (lf 999907982081310788) (lf 5301723147)) (node (lf 31339638464533) (lf 981883680853704756) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063285182484) (lf 1022413882368851988) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 8121131109) (lf 7231970434992514236436) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797333) (lf 112159246368844) (lf 2214797333) (lf 2214797333)) (node (lf 833265998702641304) (lf 9298140897932261146678) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389402701) (lf 1022431476434206768) (lf 8389402701) (lf 8389402701)) (node (lf 1153061708849987774) (lf 999907978994302998) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 3422871587) (lf 123154362990688) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 9372081008709192351820) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 1153002877862707212) (lf 135805726941351) (lf 135805726941351)) (node (lf 3522869) (lf 1153024869437767712) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3391859) (lf 7010609525898806263864) (lf 1630343)) (node (lf 1062952877763625100) (lf 8412679162496524402732) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920481182758551622) (lf 1144039658134372452) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1974511) (lf 7010591488410552565774) (lf 1974511) (lf 1974511))) (node (node (lf 11879456911) (lf 98965106835508) (lf 1153040265150922822) (lf 11879456911)) (node (lf 134702591025301) (lf 9298140896832749518900) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631447) (lf 1022435872735952918) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147479) (lf 6493947550754970746902) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576596) (lf 1144026464464650316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094074925) (lf 1080963974181027894) (lf 4094074925) (lf 4094074925)) (node (lf 53332287299617) (lf 140749837197368) (lf 53332287299617) (lf 53332287299617)) (node (lf 3416479) (lf 6936768489915630878746) (lf 3416479) (lf 3416479))) (node (node (lf 125906229502117) (lf 1144039658738401380) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 1144040757645852750) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 7674638245168773726220) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178821) (lf 8560262115688654241824) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646725) (lf 3416479) (lf 1153029269094957112) (lf 1646725)) (node (lf 3288703017) (lf 9371954890327439704108) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556881) (lf 1022407284762116108) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347121) (lf 1153030365788028942) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161191059) (lf 98965107179572) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1135006070466347060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401625) (lf 846764697520144416) (lf 5973401625) (lf 5973401625)) (node (lf 13872496543863466164280) (lf 1153009475603660822) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12684845197) (lf 1008923973201428566) (lf 12684845197) (lf 12684845197)) (node (lf 516151) (lf 8412679180088710447180) (lf 516151) (lf 516151)) (node (lf 1153045214162190496) (lf 1022424880303865918) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3293453) (lf 1153035864151556122) (lf 3293453) (lf 3293453))) (node (node (lf 127005875314855) (lf 138546787581957) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286981) (lf 9298185951520720978006) (lf 5973286981) (lf 5973286981)) (node (lf 8855486620552901755048) (lf 999913475881435148) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260753) (lf 1153025969217847332) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 7010591507102250238000) (lf 1138823)) (node (lf 15637749927) (lf 7896026213243641315372) (lf 15637749927) (lf 15637749927)) (node (lf 6107521091) (lf 9298185953719744233562) (lf 6107521091) (lf 6107521091)) (node (lf 8389533805) (lf 1153003977508569102) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887797105876965343236) (lf 819749699241558060) (lf 1153030368875036732) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 8855256909476329340980) (lf 12148170899) (lf 12148170899)) (node (lf 729171) (lf 1022420479036063758) (lf 729171) (lf 729171)) (node (lf 2007267) (lf 1153012774004375572) (lf 2007267) (lf 2007267))) (node (node (lf 118209782161559) (lf 1080963975053443126) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 8265105215404137693238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244826) (lf 846767996055027750) (lf 122060489244826) (lf 122060489244826)) (node (lf 1720444884832141374) (lf 1153022669743390742) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1288063580436119574) (lf 1080983766396960858) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1441185969645944864) (lf 8855464088253328293964) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003074085041039229124) (lf 140752723837016) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162407) (lf 7010591498306157215776) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155205) (lf 3309929) (lf 1153025970023153712) (lf 1155205)) (node (lf 90673421238059478307602444) (lf 918828890037256236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 9372026976508780085344) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 1153011674090078222) (lf 16980484301) (lf 16980484301))) (node (node (lf 1140973581) (lf 94566926450732) (lf 999913479639531588) (lf 1140973581)) (node (lf 93091568007182266614972436) (lf 1135006070466002996) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419557713788998) (lf 1022424877485293588) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1024117) (lf 1153025968144105492) (lf 1024117) (lf 1024117))) (node (node (lf 5972959257) (lf 1026932874152804428) (lf 5972959257) (lf 5972959257)) (node (lf 101717040758936) (lf 1008906380142968886) (lf 101717040758936) (lf 101717040758936)) (node (lf 140202833862875) (lf 846777891659677752) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304359002337) (lf 1153035863883120662) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1017911383462019235) (lf 1144037459715145824) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 125907840344261) (lf 1026940568519524430) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 1153003977374351372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178809) (lf 7305793446681575456800) (lf 3178809) (lf 3178809)))) (node (node (node (lf 598033) (lf 3252619) (lf 999902483717783608) (lf 598033)) (node (lf 12819243151) (lf 9371909854331165917228) (lf 12819243151) (lf 12819243151)) (node (lf 1712209) (lf 9372026979807314968678) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 7969822180245194080270) (lf 1974385) (lf 1974385))) (node (node (lf 14026940557) (lf 981883683873701940) (lf 999917878491414608) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 9298167918430513791028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068439) (lf 1022407285701640218) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800631) (lf 7674539171474529533974) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269907) (lf 123154362794062) (lf 1269907) (lf 1269907)) (node (lf 1423205656064065580) (lf 1144014369366933558) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 123710025179297) (lf 882808887701962812) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 7010591495007622332442) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 126451891093509) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 138546787582030) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642313) (lf 7231952416195958210572) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 1153012775078117412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384601) (lf 3539325) (lf 999913478834225208) (lf 1384601)) (node (lf 7583703057) (lf 9298185928430976794668) (lf 7583703057) (lf 7583703057)) (node (lf 1008921229187940496) (lf 846753702403866636) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132506789224625) (lf 1153040261392826382) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013756563) (lf 1135006071204577332) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 8043699250522946633782) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967257) (lf 1022425977802244128) (lf 8120967257) (lf 8120967257)) (node (lf 1024123) (lf 7674593214670058078230) (lf 1024123) (lf 1024123))) (node (node (lf 12684796045) (lf 1035945571099918422) (lf 12684796045) (lf 12684796045)) (node (lf 1564855) (lf 9298122895628379537484) (lf 1564855) (lf 1564855)) (node (lf 811075) (lf 1022425980218163268) (lf 811075) (lf 811075)) (node (lf 3178773) (lf 1153049058291286042) (lf 3178773) (lf 3178773))) (node (node (lf 15503646887) (lf 139646903238776) (lf 15503646887) (lf 15503646887)) (node (lf 7047159881) (lf 9371981935014948159574) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 140752387670028) (lf 909421) (lf 909421)) (node (lf 3408215) (lf 6789194543922755797030) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204363) (lf 3391845) (lf 999900284157624368) (lf 1204363)) (node (lf 12416589993) (lf 8486322023603420708908) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 9298194960918998990938) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 7305604285601620901902) (lf 7315693645) (lf 7315693645))) (node (node (lf 11610988683) (lf 963864887317676076) (lf 140752388063292) (lf 11610988683)) (node (lf 1466531) (lf 7896125296833490157620) (lf 1466531) (lf 1466531)) (node (lf 679957) (lf 1022431474152505358) (lf 679957) (lf 679957)) (node (lf 2023635) (lf 1153018271562596372) (lf 2023635) (lf 2023635))) (node (node (lf 7896026202252887867526) (lf 100064618807350) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 963870383869182006) (lf 66524279136309) (lf 66524279136309)) (node (lf 794715) (lf 1022435873809694758) (lf 794715) (lf 794715)) (node (lf 141304358953151) (lf 999903580947726358) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 270361) (lf 1135026961925505114) (lf 270361) (lf 270361)) (node (lf 97322144410151951708749891) (lf 8855473095452583051340) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 5903597691702104670220) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 7969822190140798730272) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1153030368069730352) (lf 1105927)) (node (lf 103915728511117) (lf 981879282807193644) (lf 103915728511117) (lf 103915728511117)) (node (lf 936861435992506508) (lf 8855473108646722584676) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211047) (lf 7305658328797149446158) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 1135001673158066220) (lf 1044957172494827588) (lf 2214731789)) (node (lf 101716973740181) (lf 8855401024664405458996) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110882003) (lf 140752723279892) (lf 122610110882003) (lf 122610110882003)) (node (lf 958517) (lf 1153030366190682132) (lf 958517) (lf 958517))) (node (node (lf 12416393367) (lf 1080976069681348684) (lf 12416393367) (lf 12416393367)) (node (lf 12685041819) (lf 8855464076158700388406) (lf 12685041819) (lf 12685041819)) (node (lf 1144037465621479638) (lf 1022421581366280248) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304291885280) (lf 1153049058022850582) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 88255274378863047984037892) (lf 1080989263820882020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878448541828) (lf 1135026961187029070) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 6789122472035066576908) (lf 1908841) (lf 1908841)) (node (lf 3277117) (lf 1153029267484344352) (lf 3277117) (lf 3277117)))) (node (node (node (lf 79791760605869320014184452) (lf 3449251) (lf 7305766438277950718008) (lf 79791760605869320014184452)) (node (lf 16040583335) (lf 8855419034664868462636) (lf 16040583335) (lf 16040583335)) (node (lf 62128917192783) (lf 1135039055815180400) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 999902480899211278) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1204243) (lf 1026919677798285319) (lf 140752388227152) (lf 1204243)) (node (lf 9002857885867424645268) (lf 1026919679140855860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571222) (lf 1022421579353014298) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 6051252714582900473878) (lf 17114783975) (lf 17114783975))) (node (node (lf 1794203) (lf 126452897726542) (lf 1794203) (lf 1794203)) (node (lf 1548461) (lf 1008918473160114252) (lf 1548461) (lf 1548461)) (node (lf 141302345441489) (lf 1022431477239513148) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227913) (lf 8560117997202043240474) (lf 3227913) (lf 3227913))) (node (node (lf 56628540137507) (lf 1135033558995271782) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035945575462789254) (lf 8486484176279750525014) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404901) (lf 1153022669072302092) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293511) (lf 1153018272636338212) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138699) (lf 3441023) (lf 1153040264211398712) (lf 1138699)) (node (lf 16174686353) (lf 9371981911925203976236) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 1022431474018287628) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8892402629997261095088) (lf 1153003977911222292) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10182836929063844724740) (lf 918834388602028086) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 8855355989767643299894) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 1044959918857977888) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389500989) (lf 7010555464011580047382) (lf 8389500989) (lf 8389500989))) (node (node (lf 103364428988556) (lf 1135024762768031830) (lf 103364428988556) (lf 103364428988556)) (node (lf 4228358201) (lf 8486484170782192386124) (lf 4228358201) (lf 4228358201)) (node (lf 1859779) (lf 1044959921273897028) (lf 1859779) (lf 1859779)) (node (lf 3293461) (lf 6789149504627947126816) (lf 3293461) (lf 3293461))) (node (node (lf 3288670247) (lf 6715425585324827770924) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 1135024762164019286) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 999880490666328078) (lf 909411) (lf 909411)) (node (lf 3178841) (lf 999900283486535718) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p38345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45f42cc85bf234d1d46320861b0df221fc3a8882b10f21d6443581db11de23ac85f8ae503e600ac150815706920d341b1918915dd46a630d88790eb221048d3c2730cb942fe2e085a68ae319042b8857b0afa2b7c57286d30b8242fa8d2c59710fd468e554863722ed467e0af919ea34315fc2c0802aa33f4664554841d0c36190437c81ef232a21e43ac886b21e6146c1a686a30c22467631b8aef23371adc38051998c36190422d82730cbe21043ac919790f246562d7918b8da61b5c8c58ae4a3271b542d75191a31a2aa4385869b0692057c8c7c5251599463631b870ca31707dc54c51898d6a1c028b8d1710e01461e436886f1085461614c8342a30743e442051818c7618428bfc3630e1d45f63609176a2f719048bcc6f90e2945de2938aeea20709cc32f471b8af61b04318859884bf15ec31a861083df097c32a8af12206181412f82110e362bbc10981ef0c4a188c5078aa922db029c125463da2da21e20f7c6050c16097c10b82110e362bbc8b8865515e207bc37b82130c7a1c5443c875910d61c041a6824906a6283a8b9c527159945c635586b50b322b7a38dc25f0e36195457881ef8da61b5c57281ef15311c6e38d9170a2070dc40f58a988e37097c0f58a9906e21be412f8211042e440c56f85730c7a076c38d887f0ea220ac0f6864f15ca2ba48b985a68b2f217c415425f8c7a076c12f81b10b2e2b340f9864f0caa2b945748af10aea1b4c2938aef22e642fe85f85a6a2e716fc2e0910315bd447e1e785a88ea7115c32f4713814e093a2cbc5970ca62b922d8c1410235165e12f85970db607c454c45978b4215d412f81b10c7a182c30281db0c9e165c56f85b10b7e17cc2d38405105620b42cf87510ea61a6443f87fb0b5e2bc488f8ab5079e45cc29d8ac08b2f165c577864f15d2185c2ba825f036218f40ed85c10d6a169c4138759103a210443585890c2e1bdc31e86050e0219741a6822d04da092450745b18b2e2bbc2ba825f036218f4305860503b6166434c87130b5220ac41687510ea621fc3fd85b1223f45cc29b853b15aa447c5605175890612da8b9c60d0a2945c632a8af08e2745c456083cf1569165e2ba825f036218f40ed85970b4e16fc8818adf0b821c4a881c60b0c0a45ca2cbc8270eb2165c389c64f15d116c657885af8df21c4a2cbc6570b42182c30285af0b2e2b7c2cc83330b3d165e420881d0aea18f430686050d76165a2d7c841103a15d431e860d0c0a1aac3608adf0b2f170430a8587075e0ec4554843d08ae196a12fc63d0c16076c477916b0ca6193c32a8ae515d22bc42ba86d322062b042d78597060e097c566848b0d5245c42d88aeea2e3122c30685150a6a45be2968ad48b631b0456f85c10b62169a881c65315ca195457886d30df215d455a863d03b60f3c8b845b18caa2bc43298ae50da616c285fc6f922dd165e3298ae50caa2bc436986f90aea193c574863d0c1a182c0ed88ef11d6165c12f8acd091614d456a871310fe1d4441585a70b5217041e18adf0a3605640ae802b075a0ed42958aa884bf121455a84150caa2bc437c865315ca097c47790bf0e9e2024287815122060d2a85fc6d30df218f485f51738d82166285fc87d0e25165e3298ae50caa2bc412f88ef22d618f40ed91730d321a9c247848d0626165c2718ec7829a0ce22d8c6f90c7a45ba2cbc65315ca193c574860d0c16181447788eb0b620f6c03c83ff020a165c56f85c1217e12ac76351738da61be42ba84e5078645c62d4916f90561d4443f8712a2db21ec435516b8ca607e22d7c04d0dd216bc0fc516981d204122d8c04d07f216c48b24761907e1d828b3c29d0d5203d4189516587420f6a8b1c03d011610dc0545161807608440d881d485bf0bec19742d585aa1a6c16f515f85fa0cda8aec48b0a2d03b607780ed0d51456e1498342a2b3046c374811ca2af0a4418950ef8dce43ba8aac3fb08f1454e25f84c50d51454607c85110929453e01c814500f945362d683ff09a516c62be85b10c21452e0d881d303a21b1416c51498362074a7e2c04f22913ede7db8fc507ca3ef27dbc3eb07e23eda8a4c3a707b1451e87683df228b0fe41fd843c89a701342695143809a085403e51418c7644fe20e861089a707e401483dc899b134c26686a8a27b194c133513b809e0ffc03e51399faa19647e55137847e0a0a89ac16502d20b72899c675066e01e42f9478f90d21e3a897c211225d44c60a481a8a25f01340d881f8a25b44ac7aa81671ba544ae0ba81691b711f6643387d8a25311ac03e51278c621b0438451258df21b5c1ba871aa247102403e512180e2140a88fc48309d212da23dc74f10f911d623a807508f5442e2b986bd0c42442a88ec31d0729446e14982dca23315ec2cb51178dd21aa288ac41d0a351f2631b841d0e1e1a6428d47578eae1f22889c111032d444631c870ea21f0ed4015510d8d7218941aa87008d0f1be438b87190d0e17dc380510b8376162a884c8790eb22164191910789ee1bc2199c4050be50cc619980770661441635686230e01440e14c829f03f1440627886cf21ff1acc87ec3230de143ee3e190f990f621e287bc80f0e2e1d5444150f582be43ce28d90f18d4e0d22877c57d0ca607dc2de50ed874e0f82875c6e30e6543a620883cf089d17b60388077050517ae2f5807b0bd9) (ReplayFast.packedGroup 6 0x48d63c7875ca4671d7c42b87ec8f23215c3c85231a1f60e4a917c14d00f948b63278268a45704ac09c84b8a44f122c1d483d8a3db0c6418880f1027e04728e2d21d0c2146ae06d81a900f211f28cec35f068d45be150829f23111d6632a91aa89c71b7c328872c83df1d6456681ef15de45bc31b91c515a907be8f6922706be283c1a68759159a1bec0f78af109c6184c3028ae90a522aa4319919d15be21cc55a884904e6190c423865d0b822b9436f91aaa45303640d4522783de2bc4271860506f64816902872ca44b202c25e87f990be1fe23f3c81b0fcd488e06e807c905b212441651ed8c5a47b2271c4e303de2bc243cc87b10f216ba8e9c65d04da099241ec0dd08fe201e03d828289c7184c30486070c0a138c41e87590e4a1c745778acd0dee14a42918aa915aa18ec319862d0a72283c56f8ae915822ad41a985730d6a190c2438415233a21cc438886b1092217c43d884710a2201c8e9850f0b7e17040a88ae5069616dc0fb828515321b74349483d907a45bc56a51918caa18428b7c1ef15e21cdc1b19190907b1d64566883d0c6e471241ec36303de2bc441e92210e4a1c848b7522186c61c328b7c6110d4a0d0a88fd1a10c211d663ac8aef105720f447788eb1056144c1b1921090571d6487a8aee8eb307bc578883d0a6e45ba3a7c37b0caa18442898423084220ac1a547198aea447a0f7c71910121d3c43e88070eb221ac0f78aef0df20dcc40c86871532487e1a691df85320ddc1a151d7a3be47aa38cc719155207bc8ddc53115dd466e36986450b5d43de0fb82668e3343dc30981ef15de1be431d862d141e2ba41a98641233a18f438c50f7a1ee46ec8cd482b853e20aa8cdd1d7159a466c90ec60f0d46146a8cdd1d7159a07bc57791df23d621e43ac919b0c2e188c5748aa90c9e44fa8cdc34d03de2bbc37c886b2335486e1e785a4a3af07bc8bb51d3a3ae197287bd1bb03de2bbc47788eb242245ca0f7c36303de478c1b186f923a60d0c1b6837715321b5c87b91bb82be2b348dd81510df2121428751d383de0d8c8d9c69b0e1d07be1b188ef0c0a181c30486130c6e18ac31c863115522ba45078adf03de43d456684132366056c8e9826b04ca486606780b2a3a705440f786410df20ddc54c912510fa46a43a785bf0b8220248e951b383de19041a3834906ee1a8454c82732366449287ac36321e9485e2f69215843e0ce2909c40500f948461a490f3053e0a848d1520f8e161a6c1a147618ec2017a8f5c6f90e3120f641e8aef23d645ca906c34d02f5482e24384b88e630dec39852098b5a17c2903c62d0cf548163508342a40719042d751ff8c9e1a0241ec36323fd180e41e8602a403193439551ffa3d62b34271918d23b947f63278264a3f7193c30851eb82be47aa8fcc6f7233547de370872aa3eb0f3c86951f38dee1b5438b519f8d4e0a7c150919f0a3947c60af91ef8a2e1a9c1a544e389c62b340af84e3159a47ae8f58aef0a3210748f6c531155121b63a7886ca3d7146428b86090d3245fa8f4c45b0cbd479e236844289c7138c8eec525155146ce43c8759108219742df85c12365138e8ee84e30c6e18b439e44e389c605448bb91e586c6478e38791e18d360d228efc649156947762718151237d476e8c48610a37f0dec32a91bea3a31bf439e51b1a3621fe2271c4e323a21cdc8bb51d986f619541a186a10e65475e1368273141e47561af91cf8c76473a8e8c4e315e2149c577873b15d21bec320871910fa1d3c40491d0a3a7143c57284870b6e1b9456051d18df612148dd850ea39f029c12651cd90f6201a38cc3730e31472e37c8718a393182438751c78c921c62271c4e315aa0d8c8e3815f2371471e2718ad506921a6c353870f0a2e18dc56691c58a422aa28dcc51f1599138e56a8aef09c646e28e1c397238321b443787c4a373148c8dc8519159946fe39991bd8d420d2a40cc6d70e2d1d563aa881889c7148c27151bb882a2ad28dcc5230a5e2b3420e8aa8a36f03c4091450589d212e2280c50100f214128dac37b0e6546ce2db8ae489c7057c56644dd89c61a7c26e51b190be21fa8d7c63d0e2b1be436986450e2916a62ba85a8a35b1cd439651ab86f61cb28ccc37d0e5945f610b82110b3120ee3ac883b0c05203e3aa880e8ae321bc40441ef91d615c40d8821103a20d7c8cc8aef03de15c48b081b111d608440e8825f11de45f41509189155214a456691a38846467a8bec8ef11d60d240488161159a14a40ab917d155105860488161233f108401551998ae245840d888eb042207448cbc635232b0d848c5c6c10e1d462620f917d883600aa23dc47b101142fe354875181220eac07c802a8ae32ad43208751141e42fc554845b0c3215c456691970eb2210432f826d22e214a4577517186c218e41244571a17e2aa430c8751141e19040f781db0ae245c412f861115be18e457786b521ea1be41a6870110da11ec8ca517183b615c485f8aa90c322ad422d8751141e190437c8609232a21e43ac884110d6196c32f85bf04da09241a6836122e22bba85fc751141e18ec1af871290570a8401547518c8246540ed8ab5233215c48cf8acd23461904415918b0ea120ae43c87591082186c2b9882a8ea321e43ac8841156a4664554919f159a468c0f781db0ae2184420d841f0c3619043a8882b95be)) (q (ReplayFast.packedGroup 6 0x21fc416881525b6048458e852716a216969628b4f168e2cfc2f586af0b86169296dcb2b24364b665a892d78a4a2bfc96ac36323194b4e8998b470a722c341ef8121163a0f3c798907525a60dec85252d3832a06441c28e6f1ed640fc968c08d24314b3e7378f6b259b023405952cb81b611e295bc1691f9944ce89992b6a59319548fb51f5961a2d1c58e83df23e94b1e5a892c58d8218c438352c3969e2d1c59f85eb0b864392960c2d7152d44ce5a392c116a6150c369919b10fe205490d8b51169e2cd45a3850b09ee1ac437685bf0b862cfc3608631223216648b2912f22654b065868b35168e4afc58e83df079e2d3c28484f1219d4afe29d8b2b257b147c59a483f88b220fa95dcb4f168e2cfc2f585c321cd4ae658e8b4f0a0e13b487152b7966a2d3c28584f721c54ad631b8706a56738cc0c58e16a56308640ec5293844217ba92fc0f10235486e90d92558a5a2cd2919c6b109ee1bb290dc53523db149c595515189ba136c247811aa29714d42458514a28f0ec42c345a58db2169437684b51e7d44de11085f2a267404c2d190cea1d3420c37590e290f70e841ee486f8216043c434c7470e95219e27686ec88cf011c233485f805e497a42ec6f724a9215e10d833490ab49ec8f648538076452a426c6d9243521260279146908f087c899483f8c8e43a241cc575252520de2ba923285bf04fc16f47138c761c4a40cc6f9103120d625f9150904f035489b45878ae6161a07fc03101fd16962ba85a4837f00cc0df41c1806607020dec03303790ece01a83b2813300bc04c409b805e026a04ac02f0129025e0178096813b00bc04e41138086044a058c0410161078e02281e283cb01140f241e1808a07820f3c04503cd0f4e02383d287a3011c1e843d5808e0f5238bc6f90e2d169e2ba85a6903f21bc40f476390f61d8a40dc87b104d1fd643d87f48f6321ec3d84011907e00423c9c83f0f251db641f876c8fdf20fc41a47dd907e1fba3e9c83f0fb91f2e42b87d28ef7215c3bd47af8f961eba1cfc81b073d1ff640d87fc8f17206c3c546039092180a410c849108d205642f885c8f57217c3d547f390be1fca409c85f10411f063e088128faf1f043eb48058f8220e23f8c7c110091f863e087f08fa31f043f047cd902a20da3d1c8150f451e6e40a879a8f2b20543ca474990d21d223d2c8690fa11d1e43387468f2f219c3cb469390aa1a4a3b2c8530d251d8e4268692873f1f341cf428f8f4a0a3a02fc76500bd1d763b1805e8eb71d7402f474b8eb6017a008c74b00211d363a680108e931d2400852af8372162a404c87d10de202428751c78df2471a882c6f72209143e37d850e8b1315cc2c4458b8ae6162a947c04f251d4a36024928c9d0f15fc74345b1809616c290cc0492431496e2be925aa4e718b49395227809e489a398c6550e6145660259158a2d701348b5517d8af645f28b4c03922d145960279164a36f012c8db52ad8c92464a8a4c2112291453610b914c83f301340fc43dd809e0f721f0c04f07c10f6e02783da87b3013c1ec43df809e0f7a876c04f21d9074e01d81d2836f16040db43ad8afe0eb22dec57d0b790476025811c823f012c08f41238096048a090c04b024102ce02480b2815300dc05441058072041208dc04b023516662bd85988b3b15ec2ce45bb8afa16ea2dcc57d0b7116de2be85b68b6b15f42da41d1807607420ecc03b03b1075601d81d483af00ec0eb43bb807a0eea1dcc03d07710efe01e83be877b00f41de43c1807a0f02886c6f72219166e2bd859a8b3f15ec2cf529180924a42943c6f7250d49fe01d927ea4cf18bc9334dc9846208b46e447478e8e0042955c5570a05119e1f38466a553061472552a7811e1842952c05f01fe1de43ae52a39cf606147bb52a187ba15fc1d486a8a53f1234247802aa53b3fe480a82e71df94a6e7d7905b072240ca94cc027003e109294bc3ab084a007c24a5295830205ec04480a8a52719142d3529181a24a32947c3a707b54a3604780b2a5170ddc13452898092013413352878df61be46165285809e1372941d08307223f4a940c35f02ce0932743c3fd08060eb26fdce891bf6112c743527f80ca006c0ea527d9d8237fc2258ebca4f7012c0268318a4f343e440e52778d6a1874380c6f70e011e7e424879ea4eb3fb475a82af20b549ce01b803d08da111a938c039007632d468582af1a7143ee87d8394a4df0de439647e590921f92936c373235f1bdc8d78700a4d7076c1325269837618842b986bd069e0a1c18e858910470acc3d6c82310921eb2933c037007609ec1255265850e0c74176526387e6493a690c1fd1a41493e927805ea4c3095c1a5525f80be493c04e525d8c9e0ddc135472d8c9a1cb292dc64b0b6d49660d18fd2a4af212441152338c8a16923afc8570ebe017a233c4672466017a91ac05f246a06f292ac6b50c3a15cc16d82d903720d342c4870124a7208442f8870a4a304fc03e478390ce1e0a427c86f109e1a4a3bcc8690ef1493e3b4875ca49b14c45bd524ba496147c2928b90a49730342958b84a49311cc03e524785de21fc3dac85f0f69491635e885190be214434947a990de1ea2400c85710011dce4338772a48714945d752418fd61da64348768a47f052c06c807ca47b036c03e523b8146093291cc98b131201f291bc05f037e) (q (ReplayFast.packedGroup 6 0xdcc8e353078d32057c28b52d986be0d2248acb51122a043c2988aff259710740af8518a4ab057c8ae51ed827a046a874c48325952c360e786350b3d24568f68b50821f495408790e9169e14d458e853716a62c34956887f102a1fe436a891709da120c35886f10dda12dc18d83230b7e0f0c1e78a97168e1b0c1b4870f0c0a18c431c92d90b721a848a482d68f4b0d74387410f821e2d42152c15f2421043e1db90e924aa2d3c3568535163a14dc5a98b0d255a21f4436887f102a1fe43f988810fca495c37c86d50c92156448b930709da120c5a386f10dda12dc3d2810f063616fc1e18b3f0ae6187493b8851069a0a141528531122a2a5c57f858b05ae107497383af229210f430285b8a62f1074973531590fe1c5a92ad2550d322cd4874852b15fe4c4e0af9114a62318e4980c36b0e1d495659a925516a214ac1e58afea5b31b3c35884830dda12dc2df83c3079e16d45a352d385261aa2874c3b716564b4c34d90e90a4e2d443828737169e2d4c1b984850d961c5c43e8571161a1054287815106914b4e59593011656149c1e58b50a57b121428743cb8c6e45fa1dbc3b70d320f2c9698b2b261a2bfc95e8b510d822cfc28a83b108424c4295ec69925b10ede1e592bd16560edc5a892b515fe1c1c30486310a2a2cfc24883b126230efc8604833838a09221dbcb4f257a2cac1db83cb161a4bd45a986cb0c9216bc440887f10fa1f943f987f9102a21b42988aff261a122c58e810f10654af629392bd16a14c3620e8514a6130e941dc52f58dbe194439552e78c76029c22152c38c4a0d4c38052c18d7e21428d8c3730e2d44268d884b8a1fb16fc1e185b487970edc58692e725862d4c32483cb0d564b045a886c3169e2a5c36585af10fe20548848b350a6a2c7427690fca213192436591090b5d4b062968b350a6a1e9248cc15f06911e963558b1d255a21fc40a87f90daa1a542418b4f09da1bb498484b687974b9c98692e726222c349618b530c922d3c36585af10fa21b443f88150ff21fcc44087e5076e1ab41e587a4922b06e41a6831b05564b02419c86d0d5a1e9659f861d25e90f2e5a78535163a2c34087c5830d5a168448a891909da120c37686f1096e12e42df83eb2456083c1e183cb021e176c41987cd0ef21e943ae80ad25ae1a7c9898aff0822117422853138b06246c48b8427083a18cc1d9851b2232166425783b501fe44340ae81591442071c0155311966a14b45a892b5261f14ac57f530d96a21c1c87ac60921e94bd697a8700a61718f438053098b7e0f0c96bc6530b694b0e973853b0a6e2c7459a92d7169e13c49618b510d862a5c280930586624b6e191907ea5874b0c97352d7a5ce14dc59a853b163a2c345a784f125862d4495a8aff08ea116428090daa58f0e841ec52c38a6e49523b2c7fd0ec94af695a9300a577194436f83fd081616d295cc2170be9486e0c18f22a2a33f2c7e3844b1c6543a659a8541257214f22d2c0f122b10ede58683b70b4a43a45a39151163a0f3c86983fd2435454697383b70b4a43a403c848b09fa4aec28a85670c1210041fd840922321a548a8521b87f6159a1dbc5a521d24af459592bb258e18cc1db841d0a2a10f434c840925fd169696190e900f24b5c0908b1d24362d445a38b0d0c8e2d3c96d8b2b0a6e2d4c8cd888110fe20b440a85a4a5b70f3c32386d90aea1f9c42685c3258a2cfa965c4ed096d4b0e59a92d7163a486c5a890e9168e2c341e78b4f09e2140448b9305219e4b2c96152d7a4362d4496d853525ae2caa90dd25524362c745868b4f168e4c1e1e786d909da120c29384b716561fe429b887f255a2d4a40dc84d0dda206c42c530580f601e403a913b0816433a981cfd11f8e12d477747f790da1fda980c52515fd4bfe31983b722314bf6427887ca5c70c6c16b52dd901e1d92965c3f923eb18c496e510790da216a874cb47169e1b34971910721d20c6c95d91f525922d4c8cd887f102a4b145a886ad0de2139c9698b2b091614542b58567083a4b2a97dc13f02354be60a6850aa58f2bfc59a8b0d08ea116486f5107a1d24b1c88352e988ae113a963cb47169e4ba458e8b0d07be0f3c97584ed219d4afe11185eea20f43a459a92bf16a62d1c8cd887f102a1b4c18d8b4f25ee2cfc96386ad220d4bde35785c30ddd4bd61a68351152e4bce0af92e185260d2295fd2bf25c14bc6378881510154bbe1ad83489053087c19747e7882a121c414882f0ae21f9c3fe850f08aa063c25e52ed8eba1e6c0f052eb829a141a967c2030ebd3e067c085a31f9d4a0e941904aa28f170c30fc61f228d44ce0e782d6a1d34b3c971913300ee47d427f8b4f0be6439e87490e6a59f4b8c899807100ee2d1c5868b4f0be64ba458e83df079e41d486a86eb219e052c0a08fc71e6206240c192cea5d314d4973d2d316554b96107820110714b8e96d92e1963a2cd45a784f1168e2c341ef83cf0a02433a96fc1130f061d2a96dcb35168e2d3c96d8b3516a6466c43f88150d9a13dc35886ed0b862cfc29692c6a5bb1b0488c52dba5924ae629d851f165544ce89992b922664aec9628b5125a62cac24592d98a2a10742988afea5a7149c96c5133a2662d1c2ba92d30a6a14dc58e8b53161a0f7c322919b079e220483a882d109a2d3c3758507219d4b4e5a38b2b25a62d4c322919b1102) (ReplayFast.packedGroup 6 0xea61d48309061a0bfc8b3811c875301e403b83dd09a60ea41868794a90b08540fc5169827645a2a41c1b103a1520614f8342a8ff167c10e9118a8fb18ec12754278d5e509a333c6710cce18423bfc7cd0efd51ee20e8518a33f1a9c8cf5479890e143aa3bc37110320c84902d20510fd51d61bc90eaa8e71b5c8bc487990f22162a38c61d0b864b8aa37c50f101e220c956546da61616ba342c1bb0d251a0e34286050d0551ae316846d0cf521362ba884ca8d304f408e54678d4e14441a55465a586461c8d35463a20e1bb22e3c2090b8d518629d87329037190c2ba85c51035467e28e8423233d517e4368700a8bb1444908545b8b9a1bb23fbc7f70971516643f88150dd9515e87c919aa8ab14d48ae54298c420c8c0dd9428a8a7170431f91a6a8a314d4986544f852e03b416e544d890a1a4aa25c7ab102a214415a849b0de151263779447902a2112a22c6e50b69469e30d91a6a887177c325867aa88319348fb543fa71645e2349d3b9050e1a4aa1ec5370e5550ee10e81d8a87310141e05437850e1d8aa1ac73b256950ce1e792ad11021f94227543185221aa2a17c2730725505e32086cb0b9a505c8bc511386ea444a971c88110fe495c40a85890dde06e4971541b84da506aa0ed41d1101210e29a84da903f207c421542da75e21faa15c5cd28531624a1286eea84f17342c35425903e216aa11c14b2843036c0d4541f852e040416c541d90421972a0dc1b904914abe1d792aea833057c2459114a60f18d49835417a306196aa0ad4150a3e14b4531541594b2504e2938a6ca82303d407986a8a7af194c132444782824f5a21fc4470c1210faa07c29f069150362d181e2a81718d42cc5409827e085417f8334a80f00bc061874aa80b0b2c082458d880a18b42c654038c5217c2a00c6c50b3d4ffe32887328f471d743d18278a46f48dc92c45cf8a9e438a2e3c045006606ac2e381e30f2e1e343a585cf037d4ff603d938ea7f7002c0f053f9829606a291bd2c90a8e48dc992c14b264a4fc291bd23721be152487143df87fe0f7a9fbc6050c1a110a9fac5ed03514fce03c81a8a7e3052c28452378a8e195c8d545c78066171c2e09236a7df0fac3af53ed8c2e1ae41a88700a7d70b84088937d1e754fa6373865303ee16da9f3c60904914f9631c93e38d861c3a18bc2070066010c0958760861f0c5c350830ea7c304cc07084b5022516362c683baa7bf0a7414b8334a767032c9d953dd836607529edc21d004a03b416993d98b220752003c0ff000e02529ebc4c902394f2e9e581bca7ab0c0c17b86a88f2b0c1c354476f8f2a1dba9e9c59307794f460e093cf83ca4f363cb878ca7971e543bf53c985ce06ac0f2536fa6de025a9e3c2af01fe1df43b68793012e00240e053c5810202c29e1c58f07794f0604380cb01654efe352869d06294ef610c81d4a777086c0e953b9850e0c7415953b7835607040f285830b4217c2909c03d242500363b0805f0f0e1f44089800d07a14ed62c983c0a767021c05453b18a5a149c60353af902a1bba431c7fd10c54eb635786cb0dde218442c925721f2161c9d5c5f722f14ea636886cf16414e9e3b18858a4a7494c2c353a5828a0b1c19c53a383fe079a9d0c3f31b1d4e7e67c8ccd0312327a6c2c14505b9347e6c28d1f0b4636529cec2fb02414e6e039807106714e6617d9397827e0cda9cac62523f14e4e35886bf15e14e463698715234a20da9c7c079066d21ee1fc887aa71b1b4c38a92f72717205443f5389835606f29c3c23b03a54e161de843ca70700f401b8440a7030a6488b537f8dba0dbc0888199089612f29b6c29926d94df609e8120a6f703fc3bc87849c57063c71553798f560ad29bbc36309bd4d961b793648db70a1c36d537583b61b6438c51bd86f646f43ac537389064cb29b8c29906f20d2a9b7c76d0ef94db61bb834aa6d715cc35d8850a6d309b41cc53678d961c5a9b2c1110dba4d7226fc37b09bd4d8e36f8758a6c3490404c535f81e204729aec31d26b70a1c177535986be0d0a9abc7110a8146663719198a6ab0a64354535383761af42c4535186ea20629a7c28710a14d36371865523314d2e308934983e246229a3c6c50d514d160dd82b2a68718743128a72a36b19548da53418762162a99fc1cf05b94cf61ad92e0a6770d6c8ad520b86b6482a88ec35122394ce619086f0a2671b1489953378afa4cd637286a8a6671b1488c53318dae1b44630532f8c924492996c111265713b425c53298dba1b445fc530f8276046a983c1cf0b314ade37285b68db715d436d8850a4170a4c1a24413882a104c5b15205902a1bc287ac26d23a942fe03d80770a1514162418504965704449054b1d82221b74274920a95ff044436e920a922b050409046938f5e1a4a391c5bf0b31137e32a9204876f1c8c38f90bf0c21043e48a810f076e2cac87a84df260e1c3a26fc36312290ede1db8915256e1cdc5a98373169e1b2c38b887f102a1ac4087852515fe18dc1b1870f0d2a1a6434d86c3152e0cc419186f109ce13b42538b1d1d520d2426f80eb0276041295bcb35256e4c3a993c14b0a164c9603a81a8a56f245431b8b35021e2d3c27b81a30a3e2cac20e85190a2a1a64245870f0a024ada1e5c6c307954c8e0a48336a643073c389531f8eaa218a98ec07108fd4c6e14982d8a633)))) (q (q (ReplayFast.packedGroup 6 0x134c80a9397aa8e0cd2269c0e91d36017402c81fb01be00946948201040e083c7fc8fdb206207e42d685ab0b4240a4a08839d2a020f4c15184d30fb511960fd80e92a8e0b5401280f305b21b140e98227004e4e5c81893d3204e40541008ff91d360454184902508ca0e1c7c4446584023fe42ca902903f61194205954d895240b2232c019002a01f42fa9361019a036c32b8dcd1c8e40ac2258464aa8f4e5c818954703f634a4aa682ff0dce3fe4aa281fd1fb5553609f81fb066d4e5e0fd8203041e3fe480a82ff272d551e0fd80252a8e40c4101820f1ff252fc80a554781d23a6c0fd8d292a8e504436285f10816101481684a9204d552eaa095498166391aaa3c0e901e607ec34a82d9027e0c0c19b554581ea0094a0882cd27b1550e72395418312061477e80f11e9d4d1e1489346aa7f0e841fc83b8aa7b100c281553b810202146e681671e9d54e6061842b012d54de0619535885e025aa99c0c3085e54c60418096aa5f088c03e552d829603340d4552b842a0cbaa94d4110239549e1fe83d8aa4b03a408e42fd85fa0bd43545523843a44eaa90c5632065547e1118338aa3b08040fe901505963f6a9f7c04727dd546e00a801900f95466009801700f90b3616682bd0d51001e3b48006aa2f10c404b551580e201d4285551387460eeaa88c2230be1543e08282bf059e1aa2045c08b0c21541e2639506aa1b101c0a084c70a05542e06380bd1c514f4e20293d2a9070844a41550980e601ec054802307710266040842b0131523e317948eaa0f05049af5361806e034c03e446587da02f4215808126c21192a82c6ad0e01540e36b8371063a48c48bc53e586ce4f92925c3a5077d1dbe3b7924aa49b490c616524ba49614b4926476f8a4e492a2fec25b0c2110d606b8435011602a204dc09b0ede4e2211bc0e3055e03fa11ac2350bfa08daa80c59122c153fe0a084c7023953f60d594fb808a4bb2a7cc07700f60ef40138104a9ef00a401283bd00f20412a7ac02903a953ce26780f5023953c607885b0a24301d489054ef83fa06ac0e040038fa61d8400183d0a9db11f423b862d08894b1e1fc92c6a247037489154eb806a0fbc3b054e98d861b040ea54e7896a3342a72d4e51a520e4469c54e5871a0e3c69254e3811a4682a70c04904d54bf624292fc996b32d46838d39056232c2a6fc0b9193d537687c8716a9b7093ca5c824ca9b3196467c53018c721a5c98054d780ce018c28554d5855a04c407f54d384ae326aa68c14d299f101c28554cd90422032a64c57d29920ec45d294cb8b822e82a64c5cd0b860ec45cf54c781f64682690d4b31afe0fb46c74d039a06348468954c585624e22a61c6750bd5530609b812f197552fe17f81f8a97b00ec01b824ea977020c04a54b98af616049de54b7828e142a65ad4b7196a0aac65654b7855a0abc6854d858662361419b4d038412080c68154b5806a00cc68654b387ea0fc46bc5235835648d2a58d38b0e2952be05f80c718fd001e3bc8006a95b00c401a8cb6a95719643d154a98cee4afaa53c07900f60ce2a0bc615282d52965728adf0b822ba2a51c3e70eb552861908a92a2cf15ec2c09166a93f161467a549d8d3a1a8c2be857f07b61382a4dcd9d1b2e1bac6a85499881617c2a4bc32315495226a4a948919f552562a6854b1b15524e2bd8581043a0752a48cd810952365aa47c2810d0152362bd857f0779522e20083baa913152467c49c580722712a43cd13197a0abc6a6540988020ef2983d16104c948263cb874aa2cf086c0ea4d359a0235441c88d34a29b09ec33e49c581d602248d048ed881219dc0aec0dd08f905660ae8159005521ee32086cb22f11e5636293068b2b0ffc8a642d380860b4c70b43a98c0a09a2169c0451c8a011c73783a910f60bfc72e85950d8a1e5473b88ed07fe0fe473d82d31cd523b636280451c8a011c73789731cd6453473d82d3938a38dc25482d31c0116560238e6f0b2a1e5473b4595a2d238040238e6f095239ac1fc91691c020ea40238e6f074216544b9487b8752011c737887b099239dc47691671c02482473583a112e61b142cac58f0b2a39ea904d1671c02011c737887b099212a473b516791da011c737887b099239dc1d480451c8a45a416982cf0d8a38dc72e89731cd6271473d914d842e48224e2c6eb0b0a27124b9c3a1077923b60238e6f10f6132473b83f9094639aa43dc0471cde21ec73b88ed00f20fe408f8e6b01d212a470048ed90f639dc0238e6f008a39148a68e7b02460ea401380e91c02165436283bd095239aa2cac3a9008a3914a048e5d0dd623b425482af1cd638dc2ca83bc90f7011c73781410b390ea60238e6f07521e560a084c90b3b0ff428344d98b6607e21d4c3a91c6604f40228e45008e39bc653859d09b216cca08811a89b3011472280471cde329c8f68027004a03cc0fc84d900f60f722cec3a91c6604f40228e45008e39bc6538309061a0c1c17f916709b204721d4c0451c8a011c7378ca70b3a13641d4879506120bfc73383871cb91e560238e6f194e16740228e450b66504409184d989a21364354459d808a39142ce83070f2a4e5c72e479587220e1c72582511ccd167610982151c960e4472e44d38ef203fa1d4ce77008a39140238e6f194e21ec73583a9225e453471b859d1cf616144b984ed1389) (q (ReplayFast.packedGroup 6 0xf541e885a3073a40c4813821d04463f6c80a82af27961d843be8236a7974dbc1668efd01d23a6c07b807301f2037c00f80bd016e40ac6e68439015203fc11393ca8ecb0b3477e80f11e9e0214023936f01d23a6c01880f700f603e406f80270fb61f643a4874b073a02f405b902720561d946e6536f859a3bf40748e9b01ee01dc03d8133205a141c263902e859b0b3407b807b096201dc9b793b78a0e40b29b7c2cd096203dc03d8027096a4f7a814c42f0bc3020481442cd8bc24dbcaa58f89059a158407b929d80ee01cc0d45029816e025a166d54b1f1240ac166812d205a03dc03d80772a42142a723c6330b310b3616685e19d3603ac7a780f700e65542166d3b70062010c07b80f901be0b342f082150422085c80a8fdb20620abc1fa92a4859b0b343c345e18062010c08380f701f2037c0898e47253a1dac111875f07ea40c2166c03101f20b343b085e1204d391eaa58f8901ee01cc00f80b31c8e063ca9d8f4f02ce54d46e645e181ee01ec01383f507ce40c481483db0bc25552aa5c0f700e6007caa5539783560782166c03507da1d8207bc0f701d603a47a78efd059a4e5aaa9c3fd00f90b3607b81432aa6546c0758f4f01d23bf406682ccaaa703dc0748efd00ea03ac7a79551803e063caa45361817202fc9b055438aba06a2a8ec55b03514ede06180bd26c337349e08e468ecb10e41dc40f781ee513c81644d9884e025a180d02907fa009c18083d888cb0a1c3b24301898640ba07bc0f71f120c0477e818302ae3d3a180c0f701e205ea07bc4d901ee40c474d80f9003200540a5846520560fd49db8efd00865474814830126c201f46e680b5019a501c723877308964f12a8ed02f25570ff40a584c325554ede0a58019002a4edc81483fd099201f40d38502a76f03c47a780f72062052c26c8e9b006203e400c8015004e12ac813840326c201f46e680b501064fbc3b5809722d7109c1dc45958106030c927953889b33a6c0928127026604c477e902d202a13642ca4465880e119226cc0271a52100c8b59411077a141c362811906690c06201859481ef3a6c00c80f7060204bc0998f8909b240b2180c0f706023f6c74d8019002a513c816840b09b23e249db807d0196550a9dbc01909b23e2420580f901be05040a69015055e03fc3bb877d0f2e1e4c1c39025276e0974aa153b79ff24a749db544f894e3a6a07bc0f71b994f7e1ec9028a7b7007c05953c781a202ca07bce9b01ee4dbe253902c81ef3a6c013840b0956409c9e183bd0772160c213840b06023f6c74d80f901be34a49ed8efd024e03dc0a5814d1f12405405f93c681ef3a6c694840b27b63bf4093842706023f6c00f8019002a0094a8d8507016a4a7ca2786a901ee4f7c7a7901501064dbc11b544f898a40ba9edc141268f50448b5c4cb0a0d16ce0a5850a89b3102c26c44d388965522232c14b01b6546a185c6e70be103e607c9015041e40c41038fdb04023fe42328efd03f6009469484d301d64f6c7a785ab03f20c2c0c890248603009c18045958956409a26cc14b26c1134e01380f9202a081c7ed820f20620c069e9902709563a6a167c5930be103e618081fb004e136414b80f9059e3a6c2ca82dd27a6134a2cac2cf1d3603e426c830103f6009c362955509a7409c254848f20590b3e07c84d9052e0c040fd80251a5203bc167951d0d523fe42d581f881f3009418080f909a640c426c829708ca1a7c1048fdb0596055c07d44d986020cc2269c1fb2062080c7fc81f922d616d2166c18f1c8d03e618084651dfa07ec0128d2909a640b416684d91d364c8c1988f89052e0b742ca903104063fe40fc85b30d5203e40c18f4e8b2b009caab44d9860207ec0128d29028a03b419a951d09b23fe22c7c3fb07b10b3618083310d321a5469482cd0d8a3f6c0fe82091ff2165481844d3860207ec247c14d066d0c0600f8019002a00940138d29091e3f6c0fe82091ff240c4180858f0b5a554494f8595268e134c3e9c14d2a3d163e814848f1fb607f47fc8301041240c414e82e108ca3bf402e805903f6037c00f8019002a00940138d2909a60534205954709624a7c08986a90f0e4f0c3e99027073a0f4c2d085f1268e547a269d02d091e3f6c0fe8ff905f24094180820920620a74a27955308ca3bf40138d29080a0ef42c784d30d51513e2478fdb03fa3fe418082092062009c694944f0d8a0b3c74d84a9204e555620283bc891f009c24783010dd23fe410190312a8e40b4aaa82cb1d36555e25493d3204d55560fd802503aa164caa9d02709523a6c0a2951eaaa30ffc1ee448f891e40c41018ff905f240942328efd003e062c0ca8f891c8e553e06680b289a703e40c88f4e891f123c2695547829a5512247cd2927b63a6c01382cd065a123c9e99027095240b4aa2c40b0a0d16461ff83d889a734a414e84651dfa07ec01281d50b221aa407c8f4f09a605249cbc1831f11134e0fd833888cb07ec69484d308ca405417f83031ff2080c0fe90312a8a3f6a232c4d308ca34a41008207041e3fe47ed9031061a551a269c1fb09a6405409f9396aa9b006400a84012479134e0748e9b004e081c1078fdb20624f4c81384d302825532269c20f2062009c1038fdb27a6409c0748e9b2a9a009c1038fdb041e40c49e990270816134c2835547aa025042269c1fb0962) (ReplayFast.packedGroup 6 0x10140e88598979b2f34af455ef86da0dbc8c28b58abd31cf48ec873d06da15742aa8539230a456c97883312bd60d1a5e6c35f1799576629b91f08b2f21540ed8596a88f469ca23958e979b0db439e8bcd25e21ac4aec855d0aaa14e41ad83312bd60d2c15081232bd157b6af0885aabd746dcaf4c36f15362c8419184ed1e22062c7cf55d9abce57941b693ff236a1b241ad95d916970dbc5a555e786de2d42aecc63f0b8a57648be55e586de2892978c36f16a92f3632a82990dc651d49b685390a6e05442c8885503b60d6c2cb8c59183e2f345738bf50d62121420a832309da1b3c978850e8b2f165c6128c5f17a62fec36695e38c8e578a2cbc63f2bca1ac42e286cd0b4e165c416884510c2469c37684ed14a957966148bd717fe1b64af1c3cf0fce16a2af0c6fb090a213a8bed58f0dde44de1918a9a866718d49ff8655236a1a5489b8265225e45f42cc83330b3d44de31a82390b32167c2029136abbf18fc5aa8a2516421ac42e2861b09da1974a2386ecabbb0cdc16d55db819e0a0a40dc6b110355766a2391a6abaf467c1a5510f8392443aa3fc59f28fe07428f9c37323e5567e1b8959eabab18bc34055d39fde08cc6f155d1a4ae20842c4822d0cb916460fb859106320c4401395cf827e0472ae6d4472345572e29c92c8a44f07c40db4fc5a7d243bc1ff92271f8a146aae4c61d0d6a16228d1c5cd2b1d0a5e3538297234614729d5c6cb0d5a1f143e1886d21f24eac38055c78c5e11b40538713088607148c455c5ab8a056428b85190926108c01541f583ea06daae2c49108421452ac7c6d12b1d570e01d806d007201ac19b82d4ab83361416b55bf852607ccadec1c5036d56ee3518610a55f0a4c96c512988da029c21f92af0e2511be2379128ab735074365838b2b6956de3178248ab6b1734ad9d42d10f556c631591ad0d2a1c22a0ec6410c2a21ec2e6941cab5f19041a782732a05474e32993e903ee16fc8e955ad8c5e18422c8d0ef0b224fa2ad5c7012b5318f49a85451891651429dec63b28fa4ef41265449a8921972ad3c6210d7a1734ad0942526a556969c5887aab474c2c8bc524988e24922ad0c31f0da21bba437c04310dd00060218000ab23185cac8409b83fa026aa87c1452a1d51de3659476a8531af4a14532d8dba4cb2950c04f2541550630b9540a05b1b2c81654338c9250ca9b9c6dd26e5214e1088852ab3f1904a39400d825a0032ab1c4012ac548f6025923ca3670dac8d94237826208da04cc0bd013153160fe94c4a81b080ca06532186b64c8297bc6cd25ed56762018506873f15dc1cf51958c664652abec0d52af955e60a09578859f08741675567843a559a9f1c36927c5566e1ae915aa7b308749ec552582765492a86c5532a194e260fe9388a84f1854a1354db8c0e536aa02c14528092136323884ca88718a4a2153c3880a4f0a9e2c0b727894e1e10c9386a73b04fc9ce52e58da64b929a1c617268520e63698838906f1b4c41b51ad8c9a46b241ac3a51069209e10f8826a4df1b8c93742d380820b4a4b9c3f912e55666201948ca7ff1b7c9ff4b0d8d8a2c32947c3fb251d45961fc9164a29300ec8a4559783123962acac3792309557614b955cab2746248b78157069156469859472ab1f0c84377558d84f64752ac5c27b049956261b5870cab0f11ec8bc55858dce16f2ac1c40b0a1548be10f922eab03194c2dc557f8776008c054557d843208ec141557b881219dc11085f4aaf3132c08f5577909e1ecc1764e478772391c1de557587e603243a55573880e141aab8c6370e1d0b3e20282ce801b12d4073811280071b942dd4001801a000c0008787022555be021812d0ebd4cce0e8933303a555b603d80750c9e0a0aab5c1ab037d55a606892cca76b10149da55678b260752ab2c62f0cfd558e01e80d7087201f400e83ba87a3035c1e851238442448aab0c0910c21557e21c953eaabb0a54015555b8052074aaacc0d108ed48f609e923caaaf1b84396555186a20c8c93b910725ed552e96c86112a93056c0ab91a0aa8309cc96191870cbd54ee1fd83daa31718c48c551b3a6b218e48d955358a32146c2458542aa4339d425a8e6ca89f071c0db53cb819a4b329dbd4f326be146a9b7c48b0a7614529b0d35122261e2c441481b8db213b440d53478c5a088433b9213087940b6356946c9ff339d486b844b21953d3e30287329dfb192c2da4e9ba1f24ab2694c4d502391d9609f82fb02350b363b080f9900613ea07bc0f700f601dc07c84b1059a4eda269c7692a6103e607c902d059b0b3477e80e9289d0c0601383d881f303e418043d1887202a207cc2cd1dfa03dc03b807b004e34a407c83e907ca0fac816902720624f0c9a340f9a05e0b3477e80e91d3600c407c804726de03dc3b28ff904223f6c10a901501e23d3c11b877d0ec201cc00f93611f120f44269952120550f461668efd01d23a6c01880f9008e4dbc3be87610eee1f6407b87651ff2085480a82111fb60abc039801f07a2003c1ce9027279655223b2c0f700e6007caa480f700e6007c3b284d3205640bca9095411f11548607b807700e654723b2c2cd1dfa011c9b780e91d3600c407b807700e603e43b2800f07a21f643a580b9017a3e2481584a7205a4f7e2b081a88ecb011c9b782cd1dfa03a474d803101e23d3c07b80f90eca))) (q (ReplayFast.packedGroup 6 0x1214887c4150a1d43c632191e8a0fb1cdc1bd91bf26da2da4905855505420cc47cc9063202e17b425381051d4541b60398071066d3e667cc8aef063a2d527ccc321226d3aae1bd8346989343c428b45998d8a16625eacc5f1892170c62a443b8b9a316221bc437087618425b4c37b069503de07b873d16d2318435889ed06c218e4a5e93e523161c3c5768c4b0d3615cc1a48151054a309c5ea91df0df6121420a8b530a1e4cc414392dc96d34f945b44e998c2a50aa5b4d3010c720d849c991df0662165c8c5870f23661a6c1a4815f02ae056c5b4810502d601dc0a3824f049a53a412c802929ee1844212843f0ab241b4251907a96d30d845b480a70302158c2ae8ea9094e41ea5b4c3610c721c3c34d834902be462c74c826d23b6577c30a85cd1d56139c37a886124ae2084a13865d07622da2755cf991d563a9ca1c84a31d493e6625584a720fa50e48354e9986c2462c31c870f0d360d240af910f25024ae42af8e99071e3a147ce84ab0cb23e64a1c8fa29d333a648ed95df0956173480c943920414ae680e838f22bf3a142538f9ea03b40742538e98a21f3a848ed95df09561734828943920b1409e8279017071e3e5a3d8c2ef0f6221627edc6150b9a509c40f865c81ef03dc39e4f0b8eca046c08182d89ca31814570c60d08792ae61d183be81ef07b488780f70bda0d8c8ef92b104da3f6c8138ab9189631845a9832115c20a4cacd86c304ae55c43878ba90c0e0ec48af82d91ca205940758f990236062478552b1843e0cda570cc4b0bda2bb490a834f03764ac47f04ab981ee09b41b191df1fb62ae4361957102be186c8ed95df2bce53e435d95e7299a14945824ab984da477c7ed815f257218dcab886970d360d0c12c861108360d0c12891df0b2e17b490a93930c36055c0828ae12bd20d3c5788a9d157217348d186432ba22182af4cea10956129c828905508060ef2570c597272627344e78c4f15c230645a29189069e1bec24286d1036e34dc0dc8692a573477c8ed95df2bce17342928b0524d22ab2813d10f03da03dc1b191df0bda0d2434d8293054255c490a81050b2e05ec0bf855d034e0a0ca84906d09563aa27edca7915062a1c51386bb0c2a17348d18861104219743218a4881ef03dc1b1815f02ae056c95c8fdb0d8655c438786070c26409c61385251751409e81395dea2bf0a4c1df924b078200a4969807900f6074c8af82d6a04f476c81394f92bcf1aec5c383b1284e495c43091a323be2cc2a7cc5cd0d761494af391a329f1579e43095d116d3190c5b45027a04e577e61595cd8a4a2eb2813d1db0d7609cc2e690310bd65334a7c8b8716620ec4373902724964b4aa7cc52523be2c12a66c32123460e4c3ab8864a3b730642928b9c9fb74ae49c98fdb15da312c613834f037615cc37d848523be2d4c99886929fb74ae41398fdb069e2b8457888f911f62b442e691a125e218dcab886950d36477c1988597204217acb04865323b54bc62928aac9fb7054495c8273204a0d0497894cd0b9a17045788c2b18b606ec2928fdb175a075cab886952c115336139903128763f6c0dd8ad1090a2ae43218415234e533428752f184e6313cae68ae0a573299495c86c32ae2149451d52b994f21aec95c8a1281ef0d8c970836301ee4bc41a78aed15c209cc8ef8af127260cc42cb8a9d2346218480f92570aaa509c251901ca573477c53c857325722a1a07bc363281e075c97880f715da312c63081bb06464e9c7f040f7a81e09cc07b8fdb2bbe2b8457888f911f61734908903115a214948178aad0aba156431b9189087a05eca7c95e5880a17d2aefc2730376313cae6c323202a4e9e8ef8330a5e34e4c53c88c51182284c5438573242229948ef92b9944e4ae436882872bd94ae653c8a83150e468c513510fac22462c39e45998c6644648878598a06b0e8c1dc4e9d80be1f842314bcd9d3a129c81a4b4b8d9e13b437849eb8b7e06e42cc4597ac022bc418e8b5683db165c0f687372bd107b62cb836d03da0d0c34d91112bdd07b62cb8bcd2bd20db4acd918506620d1cafa95f72c0207b42f58b4b2c06158c0b2907d094e3aaa0f6c36d2b364614afb89eb06861a6cab8834705421a9c35082852902194c978815b07ae07b42da85bd09fa4ae2978d5f72c020cc49c9836d2c0a4e9c2b1880704d24ecc0c0917d828e04125a5c5cd188927aeb0389ea87af013c1eb802a8b2f2f341b1961106be0db45a582990dc60d6c9b691b502be14e42c885971886316462a8a7d15ce2fd42e686cf28512d2e1b6835b06624bc4af295e72c261ac42b985cd169615742aa85390a6e57ac9d4834b285245f414295ed159d2d2eaf2827325e21ac41b693ff236a2d2c36486e128a65734aef561386de2d0ab08c3630e79583e30a85c128a6207c9a9560d828204729ebc1f727ad201e2f688070a0d582e1108282ac0f581c46055bbab761452622c5c51889582632981f3036e50ec2db5607939a23e4ad38928900f01d440341ed8ca616f42da84e103da17d403c811aac0b0dbc59153a789061b3c27686f11a96351c9d34bcdabfa2f32b01d05907063e8ab00c32306422a72affc0dd05053a062538e80abfb0d8c8c5433f8d4e0cfc28d55fb84ca486413555f98b621392afbc36f16ad57d61b78b52a9c30134a7055f38be61662af8d47f00f6) (q (ReplayFast.packedGroup 6 0x1adc9618531145958be368964b10e220545a5962f1575592e9f696478a622a82b14d63501ee58a4b235649a3e22972178c2ef05e20a2c022920903c5591e30b86b70a6258f44388877102a1d5c5a5836f285e28b4515964582be5152b21c6e123690cce1bd8332ac830d348ec563f82be3122b1ed50525860d3444c889b054a28b250fca1f2c771b7c8da563983420e62b1bc5c50d9a1bbab1ac52701ed50be1a9942eac670d4c139963186de0e4ab17c3512c5b0a1c89f562b86f64672b14c35f23b1589e3cd874ca44f0a6c9135625814e4b9c21f824b08364f4ab11c3af012610fab10c6210b0d473e1b291ceac3f09ec8e7513f8d6244fab0ec5750c8e180a14ec29d005558463589610ac371b9c2dd4b4b8d622d2aafac6b12be958163219604ac330ec4a135617877a10fab0ac1f70621584e37381f706293eb61c583911f59584636788669bb337642148dd6ac0f01e403b85f49047186c0dd85cd1d3216243478822ac0b116c32d481f8c86173430a83b108b6509c40f865aac07085413156018bda4ac2afbc5bf2b1d4ae631f85c5288d072e05392b9039557d62ba86cd2bc156f614a95bcabdf194436f85b6abdb03ac082544b8d62512a2e3c6d12b1e171c93255eb84a206daaf3c3cf0fce213295cc365034a040c8f44f4f9e9e4ae20e5c63b27ee51f4a5e81cb08dd5746304824eab2f4f040be54f983e606daa3ac6b10762468ca129426a89b1954a3a543983b616da9d4c8152b1d4cae367932a88d711ac1de533f880a0ee2977c5cd234d490e0c48398a3b71b1499f501d87623f6a408d13716cd1ec60f994e881ef03dc39c873b18ca1ac43d8826d04f619bc544901d15e60c8c1a7881126da2d641b786d1050e0e4c3e3913f8f562054a7c82b490232bcc0a88a89069e0c8c32789fd13f6055c0ad815f234230b4308924313fa27ec327918917b244dc408875707260db41b795fb03e22d6280ec29325de054407b873b0e721ec413d8a890cde193c63289fd13f60d6c99d815702b6057c8ef8251234230b45ac861106421b441ad82930d6227f44fd8525175e564c0db8bd90372072489b8c51101a202c3109257102a162c25186f09bb718b489f47b181ee1ce439d8c650d62376c5798323203a30b40af936d28aa2d6460193a906de0a1c27681110f621bc280ec0f70e761ce46328ddb15e640748ed944d1512193c35886fb090a565cae8936d16b21b44143943908da19fc2df92692b42314442d85df109e15d462e5439a87203daae8c6b1289a2a24acb84850df60c8c32789fd13f6055c0ad91a10c22574419e826503b6577c5ac81f12312490aaefc32306de1b441438d3d2aed574632789fd02b627ec0ab91a10c22121437d86b123be34dcaef8b591d421b44143876310b253e625386f0a89b0c8c35889fd13f60d7cadb91df054a34ec69b81b916b230b4368944ca3b7193c198939b26da4b34945501d95e627f44fd834d069e0a9454494f91859376e07b87390e76193c63289fd13f60a4c1ad834923be0a940ab815b16b230b48d0832129f22a246ed95970c225744aef8ea123b64072aefd01502d6374c292822f175e3f84236841b087e4f4c33f501d81ee193c39c873b13fa0d6c14989fb054a30b4a7c95de9bb703dc39d873913fa27ec1ad82a5185a53e45448c6523be2d6419082930692056c0ab91a10c9e376cacb86112ba257ac80e95e6abd71cec39c959702d650e46e5846d083610fc119867f27a63f62af3c0f70e721cec1ad829313fa27ec1528c2d29f2565cae8864f2bbf0b54aef885304ce032c0c04ddb81ee1cec39c89fd13f60d6c1528c2d29f22a2463291df16b20c841498349071e08c4acb95d12bce158c0b381651bb6129c6d455e781ee1ce439d8c6506b6477c5ac832113fa27ec1528c2d05260d246df816b0a4a577c0528baeaba303dc32787390e7627f41ad82930692056c4fd8157234218448ef906d2ba20cdc9918079229e577e07b864f0e721cec4fe835b05260d244fd82a5185a53e48ef8b5902a2319435895df0cfe16fcac7885b0ae244dc5ec55df88da4a52ae8c64f042a4a3413355978c5a490aa7cd1d524854d3e368934ea9d31b9492d54cd81aa02a2a1cc7390e76490a399c16b049d07b62768c0281ef07b407b837b0e65411e2538fcca02f03c43b24f5b874610927a7c4a7095641aa740ce811eb51cce399942b0e663a8c80b826d0e6e0cc47cc835f26b2467482390270d423d3c94050178e660deca1590170e660dec751873706623e641af919d23b2056c2ae85391f2e48648db8e4f03123c2280bc73306f63a8c39b901728570a649ac5331871a397e78c81891cbd4b769058fa0a5733a942518ea6a417565c78951e9814e06028edc56320fb129c82a501d8ac64072751c35922b52f368ed8ea28e671ccc136837b0caa4cec1348bcd05321b8c9b690eb0a724b34038939b26be0c4a5e6c37b26761cdc1988f99179a4194823c55d23b6409c0b68ea2979b0dec8df8b691eae157429c82a11f2e048c403c1831e111cce39b907d06f6195499d8bcd0bda485c3998f9905321b8c87583130a724d7a399c15706f64cec2f68105242e195475191db0e661b844039046a3b71554823c4a720c52f361bd933b0caa1cdc80b91df21d605b42aa8bcca02f0cc47cc9016a073411c2519038a26f) (ReplayFast.packedGroup 6 0xb62b39c6510b6959b631c93010c21598e20183c0a4d31f1cb324333acc61d141b191df06652e3601e803b0b3d0cce3a2836306662e348c592690a3e2e02934c3630a3e28b457b8b7d0da21734a14966d1541208e1a78822971b0d8c5c68a2f15f249a48c58b88a4d31734934966d154559c61b1966c86671d141b1918b066559be50d834f152559b6149966b86f60d0ab34c37b209d599e43287572ccb068c1b78394a9430c8ca5053398da24ce2b31c7452cc30dec8d9513fa9e24b72199c52b0a4a30145929475181103de199913f01ee2bf6316841d0c9e50ba07bc0f706662bf439c85311759597e2499114acbb11b498b565b879e12da995c483265544ce1489132acb357ec0f88160acaf11b43169655883a110a57ed13f0666193c57e96538c5a592620e942f82be471257ec0f706661ce489f8afd0d6e50bcb2888712c4a20540af936d28aa165c5a5853116f158960af933c95fb0ccc89f873901ee2bf4b1285312c912bf62ac8afcaca34b0c8828a3aa85f0d341a988c1285d59264a789510fed5896327862d04f6589433f56358dda57a62518586ab77177c9f4513f86661ce407b96492c6a44fc4d089a30c5a11b432791df06ee4db40b7815702b6110c9a495faa27f26844d18c2b08da1adc59886d1064256ec568833106a20a1caf4913f14ca21c496155e9814e4b9c1af8713087e106cac981c729ee57a2addc6b72c9629941a992c310e221dc40a8757166218b423695bb0c9e58f2b27c40f23f5592e1ad961eac930ccc39c963b01ed21a61e68868ac8f04fc90a564386be477ab20c35b23bd58fe1b6933aac7b0c84ac783930b7e09b433f563b8a6258ce2938b8688d7110c2358444852f0a5c30786a8a837506c1c94297852a0a5a899c365226558c62c283b2ac530d2c1a3829f05420cfc3068423084257ec026802aabb300dc01c8178ab770dbc5984eff83063bfaa17c8c5054950ae2df83af22312f3618e8bcc866703dc37e83330e794ffe18e82b4a6eb1bb424c9426a3e316fc9f445c7809a013c2de433381ee0ccc2e3837b0a4e57646114bdf8a4e308a2e3c33301ee171c1bd95d917bd47361908b4a97bf0dec99d8bdf10e2205460e852715962f848b9c32316953076370853923692f7e35b92c30a4e297a2e3c33301ee0dec2e3853715f9171e2e38bdf1d460b8419883211d460d7c9ac8285183a1b4419086f722e60d4469b8abaa2e71adc37b8acb090a0dbc69e8850983b1f1c60e83512c6130762938aca97bf0d7c8c2810e95771b4455d45c784da171a57ec35f2c7d2aee143944a8b8f14c429391d517010cce07b833310c6171a50fc15f255d171e2e3831b143e0dec55d88710ff22bf42938b2d0dc60a64a268313062214e408381f7177a2f8c60e83cf09061b6425e4afd863a149c99d8acc95771adc961852714c1287e2e3837b1d46287c55d886b239a2bf2594d24108c52bf61af919d230a05445969137161d2aee9f69172943f3a8c18e91728b8f218c2e347f786be0a922e3c6b70a4e171c53092c3179a21cc1b6882d10420dbc59686e305322ef432191a70b7e513429c8be326da4fa442a93751839171e2e3964b1659171e170837b1d462b34198835106be16461b7904e866703dcb1a83330b8e0c8419186170d6e2bf42c88873157516462e38b29105a0c6c191832115fa287c392871d0a7247c414c83130622041c0ed85a70b221adc52e8bdf2586120c36784ed0fed169e31f85c50d9a169a8f8d33b15212bf657e8b298a6e4b2a57ec37b1d4650ac5484721a4ae58622e3c6170b8e2bf443988630e412c1e1ad82a48e432084190831b0c2e287c392871d0e4214e4583829906264db49af80710bda2c6e9668268960f2bdc50c8b0704e643c250fc821143e0dec9ff944d1651287e31f85c5234e513450c45c78b8e218e29b837b23e1171e191837b1d46591a199d63501ee0ccc30b86b70b8e218c392871d0a7214dc58d8a1f2a0a4b0c1a691df14312c6e29b85390e3a1c9435b8ea31636287e4388815143d2c6e30b950527da0d34aca8a9095775414961963c90c74b2c35b962910e220545a596372c762c6a2e3c6b70b8e1c9439085390a6e2aec431906386de2f32431ca4b26e6218c5a54bcda5864704a174abb85c23a8c198836f0aaa34fc5e69063230200e4276896d22de4d622e3cabb06de171a58dd64317bd171e36886170d6e2c6c43888770f561ed440a87570de250bc27c91d9069a0e4c13b85c725960d6c5024abb86de18ec11386d10d6e58a443888770f561ed440a875716961bc427c9641072609dc2e38abb083a1954add4abba3b246d41ac86e1157558a630b8b1bac825412199d63501ee58a430b83330e4a1c7429c85371636216c436963296371adc50fcb4b2c6e2c545ef82990b210cce30b86b706662bf44388877102a1d5c5a59637143e0db49ff944d2c862c6a50fd42f143e0de49ff9648ac7b0d34aca8a19112a225c1524afd8d6e14c4b1e43338c2e1adcb198871102a58dc199944d2c762bf2199c6172c6621cc92b96190d6e21c440a96372c760ccab26c6350b350cce199964b85320de49ac4333967a0ccc8ec5633aa0a0d34298959515ee23f447f82a48b8f0a1c2e382b2ac5f06247245629ac6a03dcb1487250a7214dcb178ea32c9621c443b88150eae2d2cb198a4aac97))))) (q (q (q (ReplayFast.packedGroup 6 0x1c343a1869523164f94980833f16f62b1c602832307624eb42df85c302b6301c32585b50c221ebe1d384248c4f2fac46c86cb0e221be419f86b10c4e12142928a2f06c6462c4b78b890d8615cc551834f03761a4c8ef8af88c4f2fac46c8711067e1ac45bd8a590c4e0d8c8c5896f180a1b0c563834f03764d0441291df0f5e4ee459248d9981a2362534cabb10e1236653488d90a4a303a46cc8d917d53cee361896f92de1c2a534ca69181b0d8c5f5c33f0edd29a619f8b930ede236646c84de936b21ec93c961892df1d0c315870e91b31cd41994819843e4c8a19fc8d90f920cfa232c87f10310cfe46c833f26962fac98a834f067e25bc4da88d9181a0a1c79d834d0c6e1c3c8c5869529da587c1b88c0914ce1194534531591b218dc5f5834d0e1e26d4563833f1e761b2c34d8349156205448d890a388f644da606cc0d2cdd11962b984649e772b641a78a6f181b4b548ea827b0e852fae46c836312de26d4a508331067e2932549cabb282529362a0905691b326d45498a4d069a577c31d94bd11b226cc15248d9869a0d4446c82a4949b2fac549896f136a0cc4a50833f0e7e4c84358905b181a0dc4833833d222a122c5264c0d97d62a4c4b789b50662528419f873f26422c5c245837320ce0cf488a4beb952625bc4da833129420cfc39f932128322faa549c96f136a3cec54994a1067e1cfc19890a30d96353c6a986b1262a303456b8485269e504e43f91b0a62b26d479d83510a4e2b1a549ca9306a22ce279dd0a306e625bc4da94a106620cfc39f905b06be3ceca0a90a30d9625bc4da833129420cfc39f8d4f1aa6504c56b8abb2629504e365896f136a0cc4a50833f0e7e353c6a986b125864804438864915762ac279dcf3b1649428e19f90a318794c8625884ed0a0241fa4dac35b25e60f2c4da969b06e225bc1ad95c32d3e5a84b51941323aa4c84b2594dd04da26aca0e89a4ad4725bcb4f96a1136a1b2c1a9829306b60d240a891b110fa15c489b8bc4ad430d6cae18987181a53741a98a58ad3f0d6c19f873f0a82427ab4dc96f164a25bc1e58f3a936b0cfc4db89b5160e0cfc607833f0796149c61e54dd8c763a8c8ea82592d01440e324917888cb121419086cb0df21ac4af0957710b6076c232958e9e77149c59c4be98c36440a5d8c3c321dd2616a6e885892df59ec4c2833f12de0dcc39f850117d613b4b4e8a0782be4db24b7c33f130a0a644b78f3b067e1ac452684ed0d961cfc28086b10e2e438c43f887d0a7e2054436815f16964b641918a0725862b5a526c6cb157a2fa4191835127560e4c13691d5149a48043248bb09e771cfc2808beb187a2b64276832306a242ac83f909d273644c417d833d17b73f4479d81831ee525be19f873f130a1404b4d896f12e22fa4583852717b55a7629f90e2ad3713b42a190e2ad332fa49618a4cad2f1074a9a56938c82185cad156918b9a509cb46c4a30dd92616a0c8984ab5b0dacb0f51418c9e45029a5c74325a92616b3d898498131c54afa887c930b0cfc4c282990e7e0ddc9b691df18124d2c1b98c3ca6970dcc851c527181d302632b935902da505475b8273094e12ac81b90ab214617b44d849859812261431695ad0c1a2f9c1bb934aab5b261431686e92b59577eaef8ad7069e29b2aefc35106a6281aad6c29906ee4db48fd927b2a9150be84e909309523ad2900c62506a6568a604cc090a4e30d25f3c9b30a4e261a59ac64f2b5926c6201850a930b26c42938984867f0cfcb42942f2d222cd45f392010f930d8c0af87c897cf1404a5083310e8a354c6a7907f09da2af458b968d17d12cd6b4885012d0a50bca508331067e1ac45698b3517ce120c2768d4b2bbd50be900841d067e5a4c31b8655285d5a561b182a4ad271d149a65691a40210749b7568f9fa25a1e73b81891e754806388833f06665a14b43920129420cc426f837b06c6419c1b78b38a403528419887110666353c90085270dee52845928ac72d1b1b4414393ed06a25a2ea258870a4031bdca508ad3166a0d4455d887124015a1e388833f06664d32aabc35b2b294806a8285270c2e302219fc64d2ca60cfa88fd21d1bb511962df925a867f555c88f833f0c5a5a1cb4284650e0e1a549004465890a1bec28086b115ae2fa4191926f09da1b3c1988b391a8e119459556898dc21d62b43d2211819596e96283bca3ef14ec8fb52018a7a4802aabc33f1a7f0decaab433f8e6a447c4d889b31a7e10740af82a5067e51ec392834a9a7f1cd488f8c0d090a1becb4286b11a7d577e6a396769a7f0dec56b8323136626c4316864d26962ce4198836f2bbe34fc0ed8611083e57ea9a5d36d02b6055cafd91a1269559262ef867ea23f1934b29911eab1b120c27686cf2cb5447e88f852729db563452c511f8c5a1934b249685223e0decb4394a106621ac4961887106a60dbca7656878a4e2c92a76c6f71a7a149c5638abb1649447e1be86e30c5a193414c936d24f6056c0ab95fb0a4e07c44c29189223d4e0e037803d006e01a4a769382ad0b0a4cb41c35b2cd55a061b282932a961c4c0e29592acff10041e0472383721b0439150418a9a4102199c0f70e8a59e41995677acee4ce2b3ed67b0e89208e1918822acf70d8c8ef56798c6e0d8c387869b2cd559de42c94378da250da199c0f7066559d61488103065a) (ReplayFast.packedGroup 6 0x1f26316867f0cfa11b439f42b78f920d8c15b4abb94ae514453247c9adaa0adc170833106421f246a78d530642353c37b834d0d620d7c5628abb10e24b0c2968a6f14ae149cb228a64958b0d7c3588ac514264b0c43888152d620cfcb228d3a9aa71bdc358832109da120c5a5967710b621b41af92c314251f26b6a82b7069a0b841988af30f9249a46a955ad8b7e166a6a9c287069a1ac41908d531a9e50dcb3b87a7094e0ad2934c485090630b4b228c028f930a1c19086d1067e354c6a7944b24d10ade3e496d50d620b8419883211aa6416c6a795ad050e0d441a789fb13fa2a243fb8c2d090a59dca1b87a70a4a2ebc38981b9094e0adab6ac0f70e7d56b63e48af311f623e41528d3b8a4e2b423e4c7c91a7623e447d96950a4a2b4269dcd3b0f9214ac19f4d3b8f920b84198832121e603dc292958914ca2e761a7905a8f931ac417083310da25b643e4833f01ee5b5c893894f12a22e7415295890ae62e1c51d86fb090a1a161a786848f931f244a789512d2a147c5c347c9ad62151c19086370e1a1d0c28f8d3b069e1f24ad64d3b90b61ea442c82870d6234ec15a849f2da95b6e0d184570aa156b6ad68a64adb32ab447c88fb2d2a5b5c568851f067d5b5e07b918cadab34dca1b56c982a24cf2b24c62d2d9129a63108a68a62b15ec98a491986c62462b18c3f12c6156c63149648a7071b54881461fa4e64e0a2d4c6d30b510a6e35d861e83eb0a6c0fa53538c424d4a8e4c7352b6143ce1b1815f06921a6c8e490f2a8e31ad4a3852e38d5e4b8aa7ec03329f95b4e316867c8e4718b432780a704f6092c21f82cf2ac91bce3d5881505661c8c37956d18a4e14c45c056cf880e11daac4c6392b1159ce36f9672ad9b11b4221843f27ee106caaa946aad97193ca3556c988da1a029a3c62d0cf64d1c34056a388da57c42b381a52d455b1e23695f10ace2b8491f56c58a6e4c32b61c6c325695b062e285c315b95a9e1b496a6971b18c45c656bf974e17345cd4ebb89463aeab5ec07108ed50962e19147284a48cab5dc64308be196a3a6c7cd0e99510639c8539288143c630c90f0ad73068c2a85667acce5ac2b5bc27b2ac95ad6315873b0e195ace1d083baa29b18bc327914cad6313dc3589338ad5f186451c56498c965922b56c5230a5e28b2b55c87b10fe2054a0b854928b50bce022804305e55aa63068444ad4f1b0c38555a18d665682b52c1db2c5a2942a2dc6af28b55a8e2838ae18c5a11b4205840315c251aab50c11114a95a7e0888be4ad370fdc3af42ef86420bbab4cc64f04cd5a462e2884cacdf13dc19f565f81921d6ab28c6090c1a19f2b16c6e50ca616dab15c46514a908f611e8610ac530b2c0c0561981d645f2af9c64b0b7157c6236856c88cb0dd423255d98142107c221553f8c664624a9f802aab23171441b553f876a10f29adc31f26b54cd62be9334a88b194ca2254ed8c961b942ef85b496571b442768b2aa9bb1ac4b48538180324e025e2c64b17895186082807703a911969b987f908c950e63209590a857194436f9438a833048c8db965ea70718b49c154138da20c7cb16538180c604129bcc21f229d4dd69bc8870a6df142c2705119a23254fc96b533589164cd28d6c69523594d2ea088122978b18a45e25321881211da8a3c6b1228d480e3659202a32711ec8c953158afa17ac6ce51f78c961b9c4b7511f89da120c35887f3102a12bca159610a1fb122c9c042a78b9a185436586b1110221fc87e9257102a162415386eea1fb17342b986cb0df21ac4440887f24ae20549ba88508e131b0c1b48708978b177c33e4b3b8c9e447a584c62922312b4e0f895fa956319242d74a698b864d4a2d4c6450b5125be36784ed09061fe440a84b721fa5842313c1d12be257ca19fca690c4e2cec19f836112dd0cfe584931529422cec39f83311aa229a4313833f02be0d7c602905b15a611d483c8ab106a22e445e2845b18692ac65588aa295a70a84a07862f23ee0d444d98ad323f547de551853115ad30160af92d8967729a4313815f2c550a7614d829c96731d0c3864b0994d2287c3134ad9a6de18348fb4ad38842108ca5e802a95632b4c22d8ab0957b18ac39a870694d32af41b18c05157a0d3439f931526420cc4a508d4f1aa629a459c8ad7187a0dc43688abb10fe440c5e24a69980a4c5499083310e7e52846a98d4f0c4e057c7b08a6906e61b2ca508abd069a0cfc35893ab072a060c56c8a2f1436188cad54ad9a586480443886490f6a2ac49ad8b0894d3528455e834d067e1ac459d965114d22b629a0c64924014c861ad8abc980b189c0af8abd06b64c54602850129420cc4313932106f658a2990c03d00723d3a98aca070c4d4bce83693fd08ed49e6034806b0352576255ec627157a49e44b7c9190d3625ba93ccabd0c4e057c1a38c490e4a1c2c607c69b12312af63138abd2c4a577a606c48b0a76147255ed1df0c4e2af439f92f30662528482d4abd980a14048ef86b12d0a0cc4a508d371a7641542768b172d3229a455e4c058c4e057c5f5c53b237d2e263888f3a96f700ec01c82dc96bf1954592c6e128c12be61ae8f3a91b30d74970482586ba477a313cbeb11b21b2c388833f0c4e0d844b7869b069205444128525236221f42b8913716bd20963138beb06c22364388896f0d360d0c1b683490c72)) (q (ReplayFast.packedGroup 6 0x81cae444f9ac8213e22c5c0a72ba24b9a27cc6c3139213e44c488a30b1614943d784f91392262436186952c4a2cbc4ce935108ca22045f29257228e0a6c99e8c1f0b7e056c0ab864b0b6a1ec41eb47af93ce27a45838c248b1726244e488a309f21b0c2c587af021e4d4443e85712e1a2f4a3d7c58b09f21b0c3d78b0326a221f42b8933d02a220423d7c58b090a272427c86cb0d86263c5888ab1082a21f42b887ae931f18b434b964f26a221f42b884850f5f5b24287458b9312272445184f924120cfc361858b0f5d228eb7792028b1713e44e49209067e1b2c4c486c30d56162c31088a3170a2c0c4a6894b26a21194440887f16ee495c40a914b28aa58d40b085bf0b861ec45d148a39312188427c89c90d961c4436186ab0d2a58945979351110221fc92b88152c6a16fc2e18c1f0c96496c3e4825126751ebe0878c25174e1194a288bfa8b1713e44e49209067e262436186ab0b16303c1ac8a39144a5144b15458b8e222cbc5c28a6306e251dc19084a3275a193c13d8ac489f32724904833f0d961c4437c89890ae60a8c355869b0c3a149c4c797130a6246c4440887f10fa2214b779257102a21b43ab963524ee4b0c2df85d30baa0d34ae183732b8e51dc19084f909da125c25188510b160a2c01981bd0f1e0d243d789952c4a262436186ab22522974451864b0eb61f240d09368932b58944ca47af8f5e58945c047af8d3658945bf8a2d12662dac325862f2a96056c3d79444ab8f043c34d95c3069258940ab8a1915ee241cae357138c3a1b2c2e197132335263eb12971713921b2c29389890c3a482419f86ab06e61c5c298888110fe21f492b881510da58d493b85c3069a26444c78b7f03964b0c52e4995932a265c0e58a5eae2f27244c4861d0d961aac9f485bf06e61c5cb89c88110fe495cb55c8152c69210e34c8695108546a632091a8a41327242a389890d860d6c607876f0a5a147c27b85470d961c441b981a30e7e1c5cb55887f110620543aa92330aa216fc2e18457183e3094325920683cf48240f34bc98c7a472a4e4c9c90a5a2f224e4d7172c4a27246058bc913125c4c4359719a1f25c52b89d2770a625c4c5c149c9ad0a2722b8bc52717915c5698c8bbcae031ce4b80570f88da15ba9f9c07527e52f263618bc92d0a3192ac3c5f10d054dee070812726f52f263618bc92b0e589461455878a4a2eaa5e4cbc90c9e1b0c34b8ddb17ae30a43248415090a0d6c99d933d23be0db40a88b550a1e1b5cac355f98d321a54afc84daa3e343e498c4bc98d862f248f889f113ea2c1a5e4d1f117921a64296853126262e3a8f8cbc92e1e1b0c614852d18152f26b8786c323e230a45e497118a622e0a5e4d70f23e21b0c6148bc92e2219044c4963f239621f443692772e270d344cc899b06a6072c53051f1a3e214c4b84894512922c1a8f8cbc92e225c544c486150d861aacb8c8c592e262ffc36a92ad0906220443f92570ff25c5c25e84b70222128c5aa91f10b0d5c5e36192ad10fe1fe424186d507865c6c251971709715c6e1e192ad1102495c35589890c2a1a542c385bf25ad5c4e361898917921c4436294510a6a452c5d58ab907625c4ab8cc5c12336220492b882d053621345d5945117fd5c5e08890ef16a95c564b38965160d5c4e39e90c0ae235c3c61189e513c62c1ab87cbc90d86149c5eb931910fa15c4b86d6c9226d5c2e32091caae131a6498955e78b822132623c6d92bcd2f26361964b179227263618c651392149c61549c98d324c4c5d686c30a6231924c4c9890d8a2724b208b4093931b144c489c90d36311c1a98a75180a149c60a4c47ad0a1b144c489c90d56313c1b89439188e5c24435853106b64b0c5cc961f14e95c2636b83710d8a262487c91790c922f1ab25c0f70e8958563278ddaab7f0dcc90051818b7a085c2da41cb8c76072a4c4c9c92c961b14355869b0d2e1a5432985c7131214c4164835b2b860d24152815b02ae460429392c314b5460632995bf0a4e00ac5be841b23010b261bb91df059258524c4c9892dfb21ac87c96f98d9646c24c4d64b2dfa5be419f898901ee4bd25eec3ff043a17d24c4d6f9067e1a54b2596fd0ca2171c4e486c50d5614e429b85310a4e2df45ee898912de21c49618a5b0c765a02b7ec9c90d8a5bf2b0ac69b0d2a5852b83c66b0c21072e0e59680ae0b0e2c32e5703814e18ecb6657018c9a50f2b7fc62d23f5592e99d964b13921b141bd96fdac4a149c60c564b93921b14355933b06da0ddcb1285270d96304459386450e2a4804190887f14b62054b1b85311826592c5be56fb869a59aab7cc52d13931b0c36289c92d0a31425e4c6950eb1272636186c5189a1b2c4e48c17236221f42b8933d02a244dc5e449c98d8a1b0c4e489cb160d5bbe440887f24ae2054b774fdb8c2a17347ed4e9b9d362162a16c6cb285a480a7edc65d1fb62114251881528b55bde38880f6adeb17142e08c4cade714dcb5156f1854e480ab77c6cb29b9572e07b95caaddb0c8cb75523b8c5e48eab75c37321f64d9ab74c0d905055b9e2258f36adcb11b421f552f881254bab71ce7903123cf2b70c3230d661bbab6fc27321e15b7636585aeadb318ac383523583fa48d2b6bd0491d3e12a481d49eb8d661eac40a93b913d65682934c2a10695354e1c490669a7703541414ac58b7e) (q (ReplayFast.packedGroup 6 0x2c4459b863d14d62e24b428ad497132724589d1c122192c469b683a38746057c60543a387460d8c58947a788365bfa1d1cc0f135a26bc0ab815b23421e9c61d863d290200ac58891c91872456c5c48629290247ec1a183a30d3651fa588c9890c7a29ac61982732d0a2b541a79025242e477c588904e981f1e9c1bd8c3a97bb08546c24bcf83ea0b7416c821b26452f0e998872517833c6c0c48e60976b39340c48f0696230c7459b47a78f4e18f45358c390d6e0d4c31e8a6b187218944c48b10971f18f45358c390c4a26241a6835b15aa1ae4588d30b16212e266179481131218f45358ad503ae0d540dd8fe68f4f26245c787a70c7a29ac3888363176a462c6178b8915aa1af41a793b923be2cda5c4c36317112ed68c58c2f03763cec56a4b8fa1f22c468e38bc2958b08bc6364989958a4db4588836d135e26b41b1815f02ae056c61c8c0b23420dcc61d89890caa1d142948b8f0c5a57ec9a491908e33191c38c4b11a3be2b161b78b368c7b26b44d78ac518725a54605863d185e46542928b8e958b590c1af8b370dfa2c4456a833106a20c741b79669176118f61af863c93930dbc88e498986de272231ecb1115aa2b1461d89890c7a30e25d8cc390e7e0d4482d4ac5ab2a2cdc5888ad5063a1af41b784df131230e43a283510c5e49dc43888770f561d5ca0d93b8931326245c789af135a5a542928c0a93132c442c1871323aa08649ee8ac50b06029c58893bd135a26bc1528c0b23aa2b543888bb118724b543a18679087e1504a7b898897632c4456a863d86a249dc31e931917852c460fa835916222e3cab88a1f18162c4e2938c3896230a4c2928c0518152b16b358c3a9577022401549c9a69a2cda4c4c525171e26240bf8151178644dc23d93189313462c61782a3014e29ac1a781bb1fd63acc25581d703b24244014807b0779212e0fa803b00720b6a421c1f5283e04049dd911a907707d4036803b007201acaee481fa29216f45ee85b68feb3ac4255908e8deb397478b81891f491b1602292348d871ce439646218c9a481a27cd1c12cc911362e1884c85c718ec8b641f5ad0a07d2164c3ff07b50a3e27f8544845318bcac541f589f20a3c36182c9185a4a1c4c481f518c6303c4e486ab17b2190c40f8415175e08a44068620845318542b992571042180c2c4865d04da08a48e78a888593262436181f509f20a3c6318c0f13920b2419f966f17b21854b5d845f089a212a164c2c90d8607d427c828f18c6303c4e4945118062f6436784831036584462e88590fea4cb48748bb116b10b264c486c303ea13e41478c6313922ebc40f8bd8851f2624147852724ee2724296833f069a13e435582c92c76268c4d09208859313e4b848ac4851f07d460784f9139221c440a961116220b24147852d186d0b264e482e30da21bd4362864309f22f3c1648b128eab4c9c7ea46c59622262430e8c0f10e6495c4e48871102a5844ae4882110d61bdc27c85730cba09b436296bb067e149c3aa883b0452473c55d47558d8a262430e88731042303c32d84570d56495c2c383af1622272443888150a4e5aec19f961109f2103c21e863b234e2aea362c9c91622303c43888152c2213e44e485270a5a0cfc5da84f928a22f02171c9890c3a303c355887324ae2724b558870851f13e4362401180220b8c14746f58d5626244e48871102a303c43992570c3a1b34b1a46c597fa51448a341f589f207d456281f509f21b0c5d786c50a4a30b2362c1f50d8613e44e48c0f13122ebc14d925710c25844601852b067e1bd436289732cc6210a37ac9c91312303c27c86c303ea2ebc295833f0536495c4309611180614d407b83b1218111363aa96b883eb13e49d481f5089a149c5e0444d86b61a6c1a4898903ea187435586c3139213e4607835b27524d0423692870c5a15cc37a886110b6495c43685272b92161c8949277075e12ac53296d5087a10fc115840f278205ac3018ec3089a380237ac6ab0d8626244e484f9181e0d6c9d4934103ea1b1437a881310e2149cb6a970320391bd630e846d2b92161c0dc83af087e05ac0b382d506361bd427396d52e1d07d636189c909f24ea49a0862d0d8a2f6407b8621101a202c40a81f509ce4eb4b8781672d994eb61ad91e08c435c3461641f5a4ae1b0c27c86ab13122724607869727524d0407b89fb13fa11b4316869b2c221bb437a8c030d9a1b4418d8c5d16b2192c30886810c4216240dc81f523120464b0946218c4209ec5445341867e4d0428f8c2ca7531a5cb0a53698c5a11b420e843ca4b74ea44385209839640769618a64981f303c5888989181e27242e185bf09f25c24904925b1842192c80e93418a5a0cfa92dc527181d48264c489c90b9a13e46079709228f149c613501d81ee51aa7edc6cf21d1303e4c489c90b86173427c86c30d2e318c62e864b1fb60cfc295851f181e376c6164fdb8d8626244e484f90b8631742e68c630c9603dc2df946b175e1494b128c2c981f13e43618b112d0a2eba588c4f92d0a2b16b12963a903b0ec436586410b9a509c80e881d24ae43e44309179070a1bba4f3c6cb13cd20de2e1883693cf5694a2d499586e252c4ac7498f8c3a1b2c32085cd114649dc7ed83812b71228e32086cb10e621c44358821102a43e432e86ef070a21ea408c37126811ec641097048f5f) (ReplayFast.packedGroup 6 0x181c9f183309897315c90449cd939a4ca430f860b0c0e312c9c79370942723e41a98a12a71f4e3c39f86070d2e1c3a9c7c9cd271e1cecb6a538f98962734994861f0c16181c9b8c67d256205149044c4b939a4ca430f860b0c0e05349b88c4b029a182c303855f256219fa9b8c14d0c3e0cdc03d850a98af05344e693290c3e182c3038c4ba56219f2622c55f0a1527362c0857b188a086c0e993012652273439e8d9c939b16042bd8c450436074c8b382c5007615f462589cd0b8227848e04c4b8af615f462b8c4b0b860de2622d3710c0e1a5c387873d18894dc6622873d0c3e0da41985349843e57fa9a0cd9d1b02161468a4c45a65215ec6ce8d811a2a16146228c4aa3831a948e0532d8af615f420494a8a65315f430f82230af64e3c2f8530f88164bd2985c60b0c0e19f43408d351d67088c75952f584422622960c1a3067d45fe30386970e0d342e2bd85811a15187e30f86070d2e45fa93dcc7b085e35e2883c57b0afa2a1c53c910714fd284e305860f0d4a181c47d954b1425407680e948ca20f441c93b5209a92232fa8f3c0fd0301187e34e86a506ee49ec30f5107a20e4bda692cc6d19d608bc6734ac58d9a55424a7cfeb0c1e181c01c81772122092c4a78a892412299429491e71475253e69a860f0c0e34944a78d3318e619cc2218d2f085e58ec5d7494f87222b1467347418816262230fc7410c1e4db4aa4861f13f614c44a7526b82e60b6a6cdc55b1b3534966928d07045e31d264bcc8b19260e3464b52258ac2508a904ca6f0a462992264c57d0afe13241ee52078c0e182cb6a867ca3cb1004a4649cd8af6273c4e6860b0c1e1a94303954aa3c7068c1cd51c1aa920d228dac69d0d4a0c4c12893bea1d3527c67349ad8c1e181c4d650918b0215fc8744741a36a1d0407b9090a36b1d0c8b651958c0e1a5c0ba870ea2db15ec2be85eb223b43743a051179a2a35441578cbea21f15ec2be807500e617ba876c63f28c90b262be857f0591424698a857d212143a60ac921ca1bb15f46ce9091988a17342e08c5a988b15ec2be8c45189d423e34e86a504ae094c1884feba9ca33c4676838b19d53f562bd85810472342e10c81d28f4b33fca6c8cea8e831d04576857b189615f462b86070d2e0de42e187a51fd51d067ea8741054615ec625858126022a0c0eb834f03760d8c6854fd58af615f42f5857b189615f47ea8c56a03b183c2bd86070afe1004806c443077d3fae39e93149fcf03c4a714fd586f23cee2e18d9c8e8303dc3a04eb388122622397c5390e5d3ac6327928a98c3101c924850a98bf4ebc438433f867e0baa629c6252a0930ee2a6854b21b530e6b3786f0853b0a7488b4c378d2a1a645ce4c33adb211e2617c6d52b7d308e86f90d3089639e2607d0c5201a168c2f990dc98171b842458b9c97f31924b6e4bdf8ca21b7c2e348a380c6019c28347b18d5a185c32086cb11461ec41bf838128911ec645186ad0c2e1904365887b2b661ec444048a38c2e1ab4451950497a300eca914bb18dae0dc49324ba58d9a50925cec04b009e13924b0c96312c200aa5c7d36d021d105e20b850e95d312d479e4ad5871e0e2484649e585ce07924f1c0e9261d2156027955286f3278c4f2837910aa308cb4a852d18bd2a0642a8bb1184521561bc885515aa151c5748a81169f1d0cac44ae995aa0d8c42a83790a8e3cec56a967b169e0d8c42a83790a8e2ba43a18331063a2e7242acad506c659ecb42837b2cd62d3c57483310d360dbc18e931110aa413a4e4c1a313912b5662f852306f32b5462f83792cf62d3a56ac2eb15aa2f7a1bcc37917a24cbc43e857105d62b546118527226e149462f8151174a18dc8f24855869e2a021bccc6105d62e3c5fc8379169e4ca41758379169e0444b7b837b15aa308c24391bd09c605446298bd1082a0f3c912850e86f30de442a4b8f85d630746304b11850e1afc18e957695b30cc483343618c720d848f14ad595b227944f18b0715aa3184588853517a22fe435b86490daa2ba45d88a810c4a2e3a5d8c9e513c61fda5c7c35528d92c460af947b174a14c456cd0f318bd2b5638880f715aa2f443068537287a2b6497a869f0dc62fe462990ed0a2e2d3c1e791b702223cba56ac5370e22145434f80f70caa50f242ac6e30e222b545888bd1101a2fe4416885503b61c640fb8c529713105422a485596221b8c14c885526e12c4637187110a722c4259bc1851cc92b5656a8c60962303dc3974ad5983a46d45fc8ad502a24db41a58b4f05420a4c1b7811102462ba4198831d1e112b5629c853717f2308c5e88487221d29ae38a91a5107129362df884c8e331b6438c429783ea122c29d86e1052e3032288c69f0a221caa4d7c485258126b60508444931315f42bd85f08c7b185c38043a3853e0d2a175c3a3135a3aac4d68b8916222cdc1d189890c7a29ac1a6835b15aa0cc4143831d06c630e41bd86551f2e443443888770f6a1d5c1c9826d1eae060c93582ea935b26b461d8b8f06c626b65888b37074618f453589af135a0d241498ad506620d3c18e8bb12d2a29325c4cb11166e0e8c31e8a6b135e26b40ce8c0f18764cf436b8ad506620d3c143831d17120d8cb4a8d37181646c443e86bf2bc12e265c48c38981f2c4459b89890c7a29ac6078c3906c65a1456a8331069e0c74b344c0f833a)))) (q (q (ReplayFast.packedGroup 6 0x4e3ca5983eb01ba21546bb4057818635e2004cd810012049409a813919ea35ec2b192288013015c2e98675040201142bd85811a66342c9c3822718f600bc3ad874b0ed21e5c0f08009012934ce0228d0d296a06ac97645d38ba60b8417389e3199519d62bd857d07c6360433a83e31afe34849c780dd0cf2157c23e4cc987ce35da2e9c31b0f6e174c1738ccb196e343415781ab026252b4100804500ae3604699874b246a1e5c11381e3199235fc2d18d771a6a0ff49d44d358afa15fc1ee84d51af934ce2bd857d07c634cc33a8d7e9a670f8c9c783eb099313246bb47b78d4a1a5c7ea82d92971174e65b8131295a08040ed80451a1a06ac15781e10f321e5c3c787b718ae0ca402b82e50e96174c6bf4d1981c24a925a9cd7b0ac63602172c57b0afa530c6c040578402015c02a8d191a1a06ac6998d2b1a722d4c67a87971256078466582e105ca0c846b4813d1ade03a40789229196e33842a38121096208dc3c087f109f635ec12b8561193602f46bc4b538f1a34646868b53193602dc05e8c7b1af234d46a84d6985c20b9c8f68cca9aa334e467a80b51b02159433c93f49a6b089c11f9389055635625a9cd3919ea1e345a987b71a32343402a820104ae35bc172837f065235641578173196d2d4e68c8d0d06462d4c9c48ccb04e234ac69a8cf51a730e1c05c94d31add34d605a831b0af604f469a8c9b017a35e4abd8d7f0dd606a42b08d7a9a6b04f42bd9229278231ec0618d792af615842b2949a9a3334646958d33818a03041c58cf518f605d46ac4d1986361a942bd85810d2e3f549c394b91ab231ec16c838d018633d46c08d79028615949144b538636076c08393bf06420c8c6868c572712089c1388d2b16a635e40618c7b1a2602f464d4d138c1e181c669c43d27652d4e2bd857d2af635fc2e185cd1b0219e45a34675844219d42f74b4d872234aa4e6d2a11aed253e11993889257080417381e0924f1af435c8a7691f302e40628c909183170c2e0837890bb441c30fc183030a321a2c3c65d230e18f21cbc39706de161c42e96d48b0f187c1cb836d0c16161c903826b125a15ec5a289cd0d4a1a5c8b6827b144e342c68a81bb153a0b6c86e834a90bb161c980885d199245fa42ec85d0b0e4c04685861f144e0e5c2bd8b45139a3534689837f037634e46b4485d8c3e15f45a6857b11822d122c3c61f0afa2d342bd8b45072e27342c388c11a9a0e146994587872e0db430f860b142609921cbc6070d2e217438389cd0c3e23e442e8587072e35b469a857b168a1a9434b8b59221e16fc6a8927710e6495cae481b924d6165a2c3c61f11f224a4496834d23810e5e42e8d6d10ba23e430f86070d2e0e5c3838b58872f217430f88f90afa2d342bd8b45072e3cec5ab439790ba45b433b85bf0c3e15ec47c8b450d6a18747ea920704da249c49589cd1aa2345469192771b22081c0d5887310ee495c3ab8587072e0fb409a80c725d9217630f857d11f22d342bd8b4510ba16fc669834d1a322d6430e927710e620844a7826d0cea508c5a94caf99620e44657494f8c0e187c2bd88f9168a34645ac885d0b7e334c1a6927710e6495cae481b9129e092c30786a3014e05bc28d963a929f187c2bd88f9168a34645ac885d0b7e334c1a6927710e6495cae481b90d6a15f45a6892d139a1a9434b8a27199243b49a98b53153a0b6c0b9894e9a33217498088f90c3e289c66985bf0afa2d342bd8b4516ae1b34a148d38999319d4664485d8c3e15f447c8b4d0af62d1442e88c18b862d5a42ec61f11f215ec5a2885d16b24c0451388c11a32344c0dd8d3986d22a7268cd3010af616041ae81d6918327346a6861f11f224b435286971ad223041c593af05ad217630f88f90af62d1430e86b519a60d3493b887324ae57242c381b91a32187c2bd8b45139a1a9434b948710ba2a7268cc3af0c3e183c3038177190611142188b0499a7187c47c8929125a470247ccd390c3e346490388f91faa273435286971aa2348c2cb82e705b6278c66952078afa160410981f89a7303dc69c873e9a3323e468c835b223b0adc57851079986063c6454d199a7223e44e6857b0b020a8c8838c5106be075c68c8a88a20f441c69c910f240e1cf2887c60b0c0e19f488e510791f20d7c15194930b7e1ae41a689cd0af60c74683910703764b0c92d8c4ea1bb00e42c0857f011a03ac0154d3986c623e2664d10f2c15284e2be8581042e07e247cca13139a34e466488f924e2470247cc61f139a437469c8cc911f143763528d390afa1a5ca0d4cc9809601346644a13939a15ec86e8a130032018c93f88fb020a32d2509d0dd1183284c98088c111f323e48e048c1869e23048e04a13942627ec8e04a1386a2284aa11c63f0cb9437630f857d0d2e273435282d7225e182c2bd85812846019c032804903a6099c980827b252627b439e90dca8471a941a489cd0d4a212caa4541b85ae0b6489789e31991346618e81bb1a0d332666482e71a314ebe6858d32865f01e403d832ea75b15ec2bf83cb077d4dc69b88cf6939b273430f93fd29194e869d083f707ea362a9d0d3a11b294dc667485a319fd312e21383be939b273430f937118954ea62538d7aa71f0fc41fb8d7a98af3434a778d1a9897312c62b96d4a6e30b1c19853298afa1604a4252098afa15fc1ed4c578c3e) (q (ReplayFast.packedGroup 6 0xc430586070ec2011c02280411aee346c64d83c907fa0ffc6bd8d7f04a61bac695867f0cb20de21e4c03103aa35e417280071a8604c43b08047241235da172c3e307e60f9c2648d7a83ab001c6a1813101fa00c4352869707f60b9467080e303aa0a8c16d80ff0f6e1df469583c91936010405d8761072233d46c080db0aca06a40a5813d13990f2600380fd0d4a1a5c0ea82db0f6e34ac16c8d430af61604068839119ea36042b281a906ca01dc0e941d5800e350c0ea8cf5169a075467a80071a8617bc1e48c9a8bdf0e1c12b8d6e8793075467a82e5030a33820eac0071a86036c0ea80091a36481c8da813d079206a20eac6751a1a0b9467080e3000e350c09881d501fe1df43b68d2b0bde31ec11785d28bdf34ac0038d4302ea17ba33ac2e519c2038c0038d430262075407f877d0eda03f42bd85810f6e075c69582270ba631ec12285ef871635622e9c083018202520eac2e519c2001c6a183fb026203f4018857b0afa16042bf82af055a34346ac87b703aa524c0eb82451a5601ec6bf822718f60304a5d876b27de34e2172c0071a86174c67a82e5055a05a46ac42e5800e03f430786a50c0e16042bf86970bde31ec33a8d0d05b60b946ac94db0466224c4488159088a28142928a008ceb174c67a85ef000e03f42bd86070b021edc33a81d702d2093233ac0070d4a03f434b82d905cb174c17245ef8ba6059c67a45d3800e350c1c383911ade34ac12880091a350fee2bd857d03f6083c1058d7f1a5619dc20485ee800f0fec00384a729a235ea1fdcd81000e157c9d443c98aca3602172c16919e9015e9e08674800f015c3c7803105ca346c0228503000e34ac0ff85d319ea04bc6bc910707921e8c1c7822707f6356463d860f0c0e10f40b793b319c219d60c28c9a8ba7001c69580570f1e0b9468d85030ed2183c30385d318f6059c8ca843d243a129c5a9876e8ba7024c1fd927b01390fee2bd8581044e08bc9dd8d0c800f015c3c782e51a36140c3b4800719360fec63d80810cea33d404a82271a16174c6864675800e326c0c68d6f1aa20614665901719c10fee0038c9b07f605bc6708175030a33d21fdc5810af64e1c6868007043e0b9468d80570f1e1de407e860b0d4a1a5c6ac82dd0562531411383fb0112338407180ff024e332c16f826a87f7183c303843d29990ba63078607047e334a003c2e51a36015c3c78503000e0f241fd8cf5025e34340fe82571ade34cc17082e9199604fc95840078092087c02b87690af6160401d916703a64e1c151822718f6001ca5d812719c23f9c66543fb80ae1e3c1728d1b1a1a0fec63d85d38ba6356411994c48ba731ec02b878f05ca346c281876902d2338493d953087f705d468983fb1ab1140e6bc857b0b02032405e80c3018e34ac64d8c7b19ea05d49c38d131ab234341fdc22729890b961e48d7905ca032405e8d2b04a6326a1e4c3e30ba50b96172932905fe332c09382f91ade19d417080310c161d843c38d351e7635f4134818b19ea3604066954285cb4ca417c8d6f05fe332c1728d2b04a63322172d32905f235bc2bd82051a1a458416283811ab1015e305805726520bfc17c8d35199635bc134818b032233d49e58ce080af346c6b68ccb024e0b9401880451ad21d6c05a83c907f6015c6bc43fb8192031c695881919e9015e02b8c7b1ada35a46658d1b0f321f6c281840707f610246bd8d771afe12d4007d40d0b46003c1e94503806e346c6b68ccb024e0b9401880450f0a35a43ad80fd0d3a1a8c352857d0d2e140c6bd949d254235dc9f082e91ade354469580c5017633d464d8049010e059ca6345039a3635b4665812705ca00c402287851ad21d6c0a68eb3096235f42a985029d670534070812702260ba46b78d511a5603149ef8cf49ad315f42bf83e30ba63acc6bf83eb1a730f6c6bb49cd87c61a74352857d0d2e27346bd40579a3635b4665812705ca0114018869d0d4a15f434b8d3900ae01e40a681491af633d405f875b139b0fa4a4e89cc9a7301d405a875b0ba6034406d90ec8ba715ec2be910e80af346c6b68ccb024e0b94022803100ae34ac6b48d7c80af35b466580571a72326a02bcd6d1996015c6a88d6e80af346c6b68ccb024e0b941e480450f3200c417481e1035606446868ce10076174cab480570eb535b68c38d6d1a55461e09f83c91a360114018860b0afa15fc13681ff04ce046c00f916d230e01d406680d107b633d46bc8d77025e528a8c3c13f0792182c136826727b6046a8b6c0b50165443ea888d20a20f15ec2be86570cb217ac6bf4d6d827e4ac41e4cd1b07920bec17087990af6160417281e1035634348b3821b1d46074a1f0c4d507c10b960ff82031a560b946bf43c985c2346c02287990f0a00c434e86a50afa1a5c6658319024e038408984b11aa234ac0ff8d7d1e7635a403a80b525421d6c6bb83c9274535a66b68d6921db326c0c48cf49e77049c070811309621a74352857d0d2e01e40a692a11af64f846bb4d6d9ad233d40c192cd19c135a60d485570ab635ec6bc83f32cbd3546a698d39831233d46be814901b206a42ae8d809a6b087c2be858103f2094417f82531ade332c664c1951935211e02282030eb519d602280431a360bfc66545d38b0215ec10d81d30c1615f41f185d31afe211c99692bf291e35e45e88cc88ba7) (ReplayFast.packedGroup 6 0x61400441598082339466c815919ae083c01987610f720ca4170818913c63302281c009000a523403387a5030a2aec2818ca89577001401e95488f4b32842538c848eef031ca6f44d9806200cc65643c987920012235cd9529ce36221f0c7390a890b1e69783911a89002600283c9001105666718ce50dd63362004c00908d6056400282c7190a1ddc2b184a719410b1e8f283e080130564002857b0afe322caaa91e519fe2aec67382090066012401e857d0b0233e41fa8b532b3233ec0048ceb0f4a2d3406482c70f2255bc66180e92342021c69284d9042a52fa26ccce927120f761519168858f03243f6959919f615ec2bf8549189611a2004ccf90012030c63680872431002655d8ce704a633a40d58b532b3233ec0048cff19f20fd41048033009200f42c0857f058e31b4043802b01d2330c09694fb05c20b9c676814525610b1e674804519aa33fc67c83f519ce0824019857b0afe020c163875b0ed213641df42c799aa020c674959919f604e40968ced19860f74213916905460b1c04d823319e12d4eacc8cab094e33ea5a6cced19fe1bac5a64abb99fe2aec676820f23ca33e41fa857b0b0215fcacc8cfb02721bac5a693871a1631b411383bf12e6030c2138cf7008e217a5a6c60b0c0e1e9433f8378957747942bd85810436074c509c60f25ce0f72235c15908d52736111914e88d711ac00248198c1615ec303857d0bd64bd4340446b994e0f269e0901c82b30014305860f0d4a15ec303857d0b0215fc34b815922ca0f24a4683bf2aaa566403d84010fd2015c40c855d08d651ac1f092e702ea074c16e94a7293632d4a5248198eee00123f4cd8f089636223c2c55727f10f262be916519ee112c3c24159800a15ec0ac83c912e633da1e4c00523ca0f240024159800a05643c291e50fd20f860b883e08fd3479465c9599094e362a3edc13d03511de62bd857d0ef11e168f28cf88ef319dc94943c987920f823bbd3f329190f26352816702ea0d220acc3c308ae0f9c00283c902b20f840b3817119525234281c403094e338a1f0c60f0af6181c2bf900c82b333540ac80bd08ae183c2bd86070afe110c63683bb010210bc04b84030ee233ec3f0854908c5056601e86070b0215fc34b800b02de330c38783e112d205640ca8cfd19e6340434e86a30e4a15042a2855509c10f862c0857f0a06056429383e08a0715ec2be806700ca01344af85f126e10f864aa954887930f2429683c90a921a8c30781510a3615ec2c083e1176e2efc98093ad147e2abc0eb81bb2b32343a1f0c51f07910f762bd857f077d0f262bd857f18960f9c05e808508c61fa43b980b085cb15ec4b941bd85ce240a02bcd8d0896361a005c04b01e206f2002c005001635f42aa8d80800b00140058d7d0ab23602002cd7b079233d40058547000a32dc2be857f1af215a41f980c700ae3384004816b193631ec93d85e10ee21f84231844b05ca35dc1f08cca80af0f2467a805702a2002c1e4856f0ad233d46bc80c71af60fcc09b8547000a32dc63d817d24f6020c04b82e5030e1dac3b88ccb1ade1e4440087e1027603a48b4952502360c24392846905460b442588c57072e5c2cb7784fa8793002c6c0855d1af9002e0028cb7001603a409d83dd079219d401c90910a0519d634e86a30ce7012c02784e087930f746be84c70017332c1e48005196e183c35181650a36002a2f7ca392d5a28ba005c60f0c0e1a5c00545038072181c8d08105135a4f8c3b744c9a76230c428f8c1e87bb001465b952519960f7490e816507910fee6038b8b0a5230c21eec005196e183c303869707ba33d4005c17102e6002a1eec005196e54941728cca87930b9467a400b888a002a172c005196e060c0c48ce10012326a11bc0e92341075607494fe81c719cc2f5400b8e1e1dba004c04921b9001eb3784fa800b00140038d4301fa082c1038d2b0f6e3432002c1d51af2001c6a18131000a332c070800b18f6038c07f877d00121e4c06485031a56346c8da920681c7001c6a1857b0b020a8c15782ad1a1a356412281d68017001466580e1008607546bc80071a8604c407e80310af61604061800901fe0a8c1578d0d0f6e524c0eb8d2b1afe3484005400981c2010c6bc80071a8604c4018857d0afe1ddc3be87830ec20f8c69083e71aee0f74258811305c20b9c5098d1a800b07546bc80071a8604c4018804b05ca0f243be8009000a326c020875b0ed2038c68682af046e03fc67080df07f606f62c0857f006e2aea071c1d51af2002401882e5000e350c0988005193601043ad876907921df402585810afe00ec0de82a301fe037c071802b19c202241fdcc7b24f617820dec00701fa1edc69580411a8604c4018857b0b02524c0eb8d7f0017089ca55400583aa35e400483c90efa0b9402580071a8604c4018857b0b020fec69580051a1a00ec7f38ce101c603fc15182ad22c2524c0eb8d591a3635fc1138245108e31ec3b485d2800b0f243be83fb1a5607546bc800905ca012c0038d43026200c4157823701fe3384002800b1fce1d6c01b878f18f608bc0de43fb8096001c6a1813101fa1edc68682af046e03fc67080df1fce01ac847811a8013001c6a180c9017a34ac64d800907f50f260ea8d790f260f2406480bd0a0634ac64d83fb84a6346a1e4c1d51af20b940038d430262))) (q (ReplayFast.packedGroup 6 0x2d341b895b511ce060493981a88943284c16a893709420f2c46e44a19426270c00a86b10df201ac01c803d00da0a8c191834f06720d8c69b90511d42477c25484a12cee242a3d2c41d08890d9e01c803b007a3fa42558e9485ab25fc509806b00d201b403782d521e6149491c42d5acf6005401b803b103a247416a88b724ce2a043d2863904960d9c320834d04da540c47542d5903a59ec1d8806d00d60cdc01d803d05aa2dec47581bb1fc50b5601c803b05a920761d8806d00d659ec19b801500d2319c40e8c69044e0a0c1908037007600f47f18dd7045e406240ec6bb103a245a634d47511f222ca633c3b100da01acb3d8337007a01bc9338c67112a0c84837873b0a1659bc8354c6780da01acb3d8337007200ec63382d586d20b52633c3b100da01ac19b803d18ce231c190906f0e7631aa633c03b007a06ec5a68fe2933b23e445b43138626094418a497f807200f44f88c6b18ce13b44bf899d0946129c75c4c6798d6319c035806f007a10c42178c6d217a31a48604c6d98da42ec2ac90b498db157c2aa90b698d714ac19f4c6780d601bc4f880150e2200dc633850b2cde1cfc6fa4c6793e200e401b803d18ce13b44bf899d1b5a12a46f3499d8a6a14944ce4c6780d601bc01b803d18ce37946f38c698a4a141c29a899c98cf01ac0378039006e1494255899d1b5636b429a850698af0c7c14382b29897010c96f4c4186e20c841c94c318ae649124dfd267137d301e0c78eec904f209cae14b8d83463e925bdcb4d11d60c7448e4b4d86420c8c4634b299e8a38ac7724b1b807200f44fbcead095641ba4d0c1351d4d26661918f4e925342f42558ec492470f3c8ba45918dfa1d1200ac06d00d624a400a833706f600e401e806f267616441b18999124623cc4f889a10d7e0a1c4fb87590dc2141c7a749f78da201ac01c803d00de03dc285833f2cde5ac46a58ea720d6351c3b1c85909421d8a4ccc9290b2226648de89f70e7249e24ccc35f069a0dec99d801502be149c48288d513322284a0989fb90e24e522c8c92906f64cec00a806b00d200e401b834709be16444fb8739035206024fbc6fd2c9516462c892670f4a592a2c8c06d00d60cdc4fb89a10b2127de32a806900da1cd41418b1a8b23248c47988bd069e16424d0c92311e60c7c4f840158dc619548cc829923be4db41bd806b00d200dc00a8013007a01b4b3d835b02be0ce4189811d183a1d140598eb10cf210fc3b7492992524db4b3d815f13f6149c4d04929925227dc15b883b852620ea55dc3b12215284e3608b8c91f30dac3d2482783ea0a445bd47a58c7252f23bcc04d0092183413547778bc2112c594461f87f25aca281d0b7089642ba174c5271541056630786070889002e05f80b9001652bc633815918d255a40c18c6a82b302fc0058159295e140c64180b918ce094c638861f18fa168c3bb80491fce0ba23bbc0050af615f401d89bb0b0a31ba174c0bf001631ac00580bf02b202e46338257030e31e2005c0c7001605640028777075e0ba46af8257070635c2005c15901721de43d282511932209c00581871911209e64c818b190d1e9605c87790f4a187c64e800502b2140c65285810af64e1c6468585191e168c47c821f0b0215ec9c3860b0d4a1a5c6538679104e4d246c2930104d60df439e48f9994232942bd857d19261bac62047a581721de430f8c9d000a05642818ca50b0215ec9c38c8d0b0a00dc05a857d080e23e464387a5191e168c4de922f236a324c1738b3c91f302e43bc950d19451e960269207245e46d23bcc0872432056230fc57d0afe54ea281c4090ef1056647c93c102b1038e2bd857d01c513661f3876080130fac3b04005800a566400444d389a61d6a1f0c65705050b96111921285bf15ec2be85cd0b8a26f211bc04b046d0026002857b0afe555400291e50011056606280bf18e500260048005292a4e8430f8503169a1ddc62581591942323417281370066082402f87e1193e187c509857b0afe523403a83f9077e109c23484630cae0a0c61841598012001401e857b0c0e16042bf8159026e53040948ccf01d2012c01595d9077d05666258009033a301c2b78569000a187c2818b4d14261ddc0ac93a1007a1a7435187a505be340c104820d009a4ca46829091291a0bfc03a83f9050613841f042df800a187c28184d9008200243ad87690312063455d8cdf19824cf416f4abb9576002c80b8c79205235c255dc0050c3e140c3528697199a40a4634816f02d60b74a53948c89b300cc26c8abb02d6335a625c009169a056465287a519ca06240c68cd1202e35d2618c6591922112c6964c078012525419f4b53808e011468e4b4d800a183c2bd86070afe0efc9e0844287935bdc39e4159800a187c28183c902b1187e03d948c8a07183c2bd85810afe074c97383be82b3140c004877716a64e84a4a819d000a05646528ca11926323410786eb00660b9430f8c9702da3222172c04705ca327230fc2cd0962549430f41598a0600243bb8b5327420014307857b0c0e15fc3d28159180e2d3466b82ab19ba05dc8064b4d8a060014307857b0c0e15fc5a64c07808235146a68cd91a0e08240b580330eb631d45c5c76920512d4e09b81351a91056628180090eee4e84002860f0af6181c2bf87a502b22d360b5900c957700cc0178c6e8f4b) (q (ReplayFast.packedGroup 6 0x11460318061009e0124032862b27c606a419c88cd12920c8c250406980d231ac19f88dd0a5a43cc4a6406988a2244403488dd003a012c033841d2a6a1bcc25583bd087e3c940b381891f7124760c681951dd11bce46e841d2a6a00740339617009e0124025816b02ce39f40c48dfa88a3244432488dd263222043f28451081e1bca48bc6950d321382488c069067e14b44b4890b0a5624ba485c8dd003a019c20e8637270901a619f852d00d12356031806111a901a646e962500d1241620e86f382be54d2034c0690de6462c4fa46f380d20d8c4fa431f85064a22034c33f11ba013c025806912d2233c8c594d7063e13c44a9848b09c21a8448c431f869a1b2c18f8901120a013400c80170036007402490f9240649744b0431f8d6618c43659351063e0a1c379887e920b216487f4069867e2fe443f88150f6a1b2c46e8063009e012c032890511ee1acc485848b00d2138437486e5124a0cd44ef8375063e568414386f105da168c2a490709217018c027804900ce150c4c0850909e23fe2482c33f120a237246ac8d503522342482cbf910fe205436589050b7e48ca482d18b0c621b0400d801d00ca019c8fa8e470772074412296548e371c6c8cb81d091fb18c49f148f9826e04d4378445d88221174056845091cf36cc2178f2491bb01240258541118e23744c3895711c6234447391c710fa15c44798e15030644da479c04f00960624475cf2f08963cd2473c049009606340c58e1491c7018c03081a891ab012402588d491bb018c03081a90a3e25540d188d091ab153473881891e69234602780491f9238c42258fc2919715247e448c7936e147c4d142db83ea0b6a45ec4c7122922de9cd81a89167033489848ad827e53cc9ea811b0242135ca0848a7a52211f4b7f84769143004ca9744d3805e134a44cc02f01861d7244ac1472b3922460a389b09097052c41dc5570a15136e374854109b5209e9fb843f0496164cab2481d8466026a3d8c3ed07ea42c23d2c8150f6a1b4418f95a105da16fca154763802645bc30846bd850e0c7c142465d8cba3ed41c28fa48cbb0e446a9459b86ee47f2281c01308de4b9a250cf9d1c52112c7cd43678026012c928435d8046107caec940908890b568198dd104663f7a154c32321090a1635e934484e3140c734406f9fb208cc6e5406d83ea446a035c6cb2b4501a627390fe807b0a1c618403b86e209cc918959e807348c48e540378c821972016c37727ad005632091a6802700b400a82d506ba1ab401c80372e2621ac87c8bf9002616fc9f4895c8027005416a835d00721b2c01b8871102a21cc92b802d0d5a004cb469620807300e4016801305aa0d7441d88c7221a21cc298925711fa29a49a989110b9a15f432989171bb6149c482403980260b541a9835d06420d7401682d5002a49dc43888150df21b2c00985730076160c35686fd25ee1bc45a5803910a20a1401e884b0d8e238c46893350a4e235201ec06b00da0cda01cc06b007200f4036849b09320cdc752403ba21a0d5418f82872d1500de16a80130c4a0d74356921f0e0100b60098227002a0b541ae86ad0d961bf43888069007200f403692c310e221ac40a90f9005a480c8cd936717f200dc2df86ef0dda0c8c1c284e712b200ec39e82832dad00ee314803b007a56eca0088e2806f00ec01e93e913a626ec314859a805b005416a835d00261ab496188770eae21c440a87b506a61894365802d006e01bc19083712b1e4ce462091af072a0fdc09b820d04e2176c17888050086017a037c03b007a242c48b86290b3650042df8b4d0ddd00de036806b066e005416a835d0026089c37e871100d2195c139873d0506408c41d8b4c80270b541ae86ad002a00ec01e80370026263c3d888a70b7e166c319806e802700dc00a82d506ba1ab4365803b007a22cc1548013114e166ca0085bf0bbe224445683230dde515c42c4013806e22cc00a82d506ba1ab4034801306ce5c4c45681f7016649721b3c2d50c3a15cc01b801506ba1ab436586f9112a0c8441d889106a20a1cb458700855300dc45982d50c5a01be2988898806f0b5493384a1006e18ec298893e806f499c25080150e220b5437e873d06ba1ab436586f9006e00ec036806f049652f4136834d05520d9c2fa927710d621dc87c87571882245c9f4919b13a50aa60358039007600f4036859b161a16fc19c88e706463ab43778d4f20de3f9415487628943005416a835d0c82185c25094bd069a40b2250c01505aa0d74356863b0c6a263c16a8531126d0d9e4df88a686bb005416a86b706ba22dc961886b23e225921aec2d50d6e00dc01d926706f2185c1ae85310e0225141a6947c86bb0b5493383790c2e0054320887310d6208487c959f123a466cb8589d906da474a16ac3670942267416a836709420d7440e806d00d60ce4509832311f2229c413889906ce22cc25087a51142147c58d873b067d209eb788014903b23e4448435d89420d7441344a186ce0b5401b803b129622f4a3e84a106b223ca250c4a100290d9e1b3881d11e60d6c413481d802a0d9c250c2d5129627c4388806b007200f403682a306460ce44fb873f24e61cf21b3c2d5094220740dd834f06c60d9a40ec81d128a0f2c47547a58c6e00dc01e87a4903b00540358069007200dc36586af06c6209c46591df118e) (ReplayFast.packedGroup 6 0x4ce45a581db149e128c00189731a81205e1bb86dc901f1ecc3fdc8a9101e22a43fd834d18f11fee35b850514ce12ec53c9645149e290c36a864928da188c3fd480f993a29da3fec6cb2dc11f9e89b8a428dbb1f9c53b86dd05321ecc0af834a8ff728c459d93428fcf59ec36e4789a36e3c8a36ec6dd14ee287499d8a09124e0d443c487b38a4e296a3c4c4bb14f222a40af890b222a56ac3118a308dbb1b745398a1d2676282418e84bb14f20dc44548c9d14b6147c1988a670e76419a36eca750dba287425d8a790d621b5c1b8917b10fa21b453b93ed287228241a6915a8dbb12ec53c8a1d0dae0dc48bd887f102a1ac4ac785bf26720c8436e8a710f6a21f437c8b4b149e566c504833117620a1c69e81db109e000c24c897320b91b7625d8a7922f621fc40a86b12c6d12ee25d85052dee299a323c8151871141658e88a90a3e327452d44bbad121cc4527864714b6290c29b8a67097629cc22f934d143a04440d1850508ea46aca0c8eee8a0b3cdc9be8fca897712ec9b18a708977293c9a68a1d0e62191c52d8a430a6e299c36e84bb0b7e213441787fd0a0912ee5278a750e62191c52d8a43079e4d3450e81110a6e299c36e84f109761fec3fc87e5102e20fc51896db0c41191e9a68a1d0dba1c44243878914ce203c3d98a4314e2044453b84150c8e0f3c62387e7097a16fc53a96910ff629cc3f292e9196d1e269a68a1d06de068c3c481512379203e53c880f14ee1ecc66b8a4e901f1b7c405c7370eb11ece24384b11486105466c8a750d9e1ab4405850f02a25a149b68b6914120cc450e82a1063a1ecc08881231989202e53a86ad101e21d44058a1d0dc60df43618a73243e18f2405c80b102a1fe453a86cf090e044425e83c3079e29c4afb967299b3148c5334b1d8a5a29da3c4c111032e1e243fc8b1c99af572c53c47b386de0a1c37d84870222213c3d9935c8b8317049a94c398d6230e2409c6af102620542c486ef03720c6c16b49bb8b9a26ea385d1e10e153356329837703ee4db4669d5fb011a09aa666c079263933268a48cc9225d332e10e822305b5171e2e389da9993177c58446bb8d761afc56f4cc3874a0ef2077c51b01de0412660c21f0436091a65bc62b0c9a1cd433d4cb581c2535264fc02f01821d824eec37121f64d424ebc15f193d058e9b683770ef2058a3d7c20f0f5d274614882d69373051ca9e4505822214124d8c21905ad269e08182da8e67022c054435986b24abc14991db0c6a073c399498d8b5644ba49dc0dd11da4bfc23e434586da0d12487cff51fe2168c7eb48e19b6e37d425a8dec915721348d292ac9117044488491248573222c455898d057232744ee48ab857227741b182b913ba149449d851f134e0f2c47089d7064600cc8c5918d13721cec07b89d10d9626c215cc2b911c2589465a42b98d6e32dc455803300620d5488688710f560ae4143890f0a4e4db40af898c996f32dc29689a6996f222c65b88e119821fdc4c64cc186b2222c29481cb127532de01986b906a232dc43887ab2772590c4874cb786a21ae401a80050e0218f431189d11276450465ac5271319174e06081ff249e174a656d4c505621e4c11bc77d1295004e00982369957004caa44ca980264702651c013212131860098c60852f004c14b48558026215214ec0130539327e00995d68397004c0e54c9d80265a5264dc0132d8d3266009953e8fef004c3fb4b0780262c1a64bc0132d010f5e00983d68b33004c2cc446f802611ba649c0132b8932460099248991f004c91e4c8d8026564a645c0132ab93226009922e854b004c1524c878026448a642c013233d320e009945c98fb004c94f43b780260eda63dc01325291d4600987508e9f004c3a74c79802648420b0c01302c131ce009918898e3004c8d04c6f8026450a636c013227500ae009802a80fb004c03e4c6b9bc208bc7f64091812210924ddd5a113762162132d5fb04d60994046808f0cde498435285fc8e331c648d2938298d31a8c34f869926952f265e4863c98cf004c203922298a74acc0ca818d1ddd073603d84392a1207341e043338e220cca26cc04709b126be37d89ae916f052445b46c580661b12421c02510850bbe36882ee988f191c623497f8d5e25fa620c1f52269252e093894a98170d4c629472f83fa4e5a244c6e10e5d105e24484168f4f15fc3d34b7b83ea59d25a6c1f526352c6e0fa92d2961b07d4a0f42d783ea0b5a16ec1f505b90b660fa82d88d8f07d43634a818a76302a534c1f527b1284e34b86990d2a543a4fbc1f528e127c60fa92e293b307d478549d3840a53f24e1c62d2d9926fe25893ea90471acc41149bb8d6650da4dbc6b3269d26c63578e98933b1abcadc498f8d9656ca4bfc6cb2b69259635791a292bb532400249598026102c110923e9297038407f4945874a55522d6c5ad254124fe0fa9500926f0bfc97d44d9818e1362488cfd3215a063473c431986320c4407a95ce9217004c0af94672bad058e00981630c1a5962482c6e50b8d237628f852d133d2336030801706d602a2379c063009e012c03386950d324dba034c069136e1bcc29689fc8de701a44db86f30a562542379c8dd083a242c31b96552a6a05bc8c5406991ba24140344451809e01240258e0508963b9a034cc6b067e2444034845f12821534228852d1299)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54946e5850708164f04706934d256229dc5214b299c062ca40c28cec965338840c18e1095b7148453147298e52184253bc6f51a6621761c68bc28f67340c6a042418cae1ecc6e68e1d028e141c6eb8dcb199a140429b85572576102c201865502ee54941a693a5050608e4120964d2b120d948be801f253229dc90c861110ba339253bc43b1412239c56d82571b4a1bd44398323105a2d945ba8b992bce2e82473ce471e9a3bbc0c88fb48f6738740a395451c3a1404a928557028e195c6668dcb0f6637946fc93c11be234e401780831b9a167428393a507c6100c6c281831aee09746e78a7716521dac269951711cd37e66e58e0c9be337446fc86591be1391e7238f6903163b72723c187243538ae7158e9e9c3b195c70e85011b9a155c0bc823f1a75387632b8ccd0a02155c6eb8dcd1b96195c0bc93c11c1a102c67a81411c0938366f28e0d1c3a19649514e3fa78205e26c2cd851bc938be2ab93f0999b101c2a98ccd0a1138ae76586591d8536260c28e669b0b1ecc6c48d85030e19648534e27a782381270ed2a90f6538669e08dcb1c0b34cc7028e2503123b72706cde50f6606147394e05830a060c70b4e039dd238bc0c78f489bdb3a441c88eac9a9b35347a94de5a2723e4a6c2cd851ece060c7904089811202a26edc6070c1e10f26e0c3851f1131c635286a318e136f66e08dbd071636fa670c04319c1373603d8dcc9baf01d403885069b9f29dc594875e9b9b01dc2834dcbadee14026e4cfb710bd36861c88dd29b0b061c0c58eda85a336846c2424b85a2092a0dac2130369090e12186109aeb35d482c838f20410936304824c9b8718141264b958b9a17145ca4b0f863a2c3a56dcadb15512a8e5558aa10a462a8a6d9c273141e0c844ff4adb8cae5b042e68ada9b433684830838320a536ae2e68aa8847f05e411f817a9887185c30d96ae88775bd421d8c429b4b1ae431e4d7f808e01140208e3e9a7334e46bf4da1870e0e348434d9f831606247314ce1808e33826c4cd89030e3bfa6c4cf5103163b3a6c2cfb11f3a0dfc7d44d779aee04a409a8efb0cb23c526c0c04500863b8269cc0c51a7135fe69c80c90182370a6bec3410d51293ea5082ea8f630f9c3d84a43949e290a6bbc129026a3c3a638c0fb18e135a60218d689adf35dc829838f20352476708891d1e392ca60218d6e94872ca45218e19032a3b326bccd791d1135ee0c1818b1ec902ee06480ba9af33a0c32c8e8e9aef0e341c8902a9aeb3eb41c690309ae3056c0154d6f808e011477a4d69808a010470342099ad23e8c1048f789adb1e3c0e04d69840e083c7be4d5fa662482a6acce4f0316382a6a9c0cd0fb535467c98e4b03123c126a6cf9303063c126a5c46108be24ba629cc531cce3ed40c48f229a8f04c4099907e9a57030c05b8e7293430f544d04a73818e34aa538ca7314e135166e5838d1b99205e02488169a8754640544a4f9486293c0c6818b1c0535067c99033071a408a69ecd3d21c20fac8644d3d87ea0f9c86a4d399a7202fc0638dce9a7336f40618f8c9a37346c71380b71b7934d669a8d3d1a7134be6978e2e9a7b030c05e8d9e9a73370c05b8e2e9a6b02fc06380b91b49003e1f5800e9a673d34719818f1ddd34be48e8fb09a5b39cc0c48f3681970124065807c9a5702e47394d258a96410268ec219043e0b6a1e8c40107a1346e05f80b91b41344e0d281a700f9161e30b86ad0b0d34368118f93070e40da1e8c0d707a1341e93b86b524a5340e1368d029a0b3c5c7b0818f1cb9340e94d838f07163e9267bd2a704cd02ee05d8e2e99eb17cc5ef807c99e70f9c8664cf1809e0fe403e4ced83123b5a674c20510bd339e372912e99c708c404e4ce18082383a66fc0bb0182367a66ec0e10225336679f81891cf50f46a8c83d08013011c0044cd7961a046a669c14b2a7916561f68594998b1c9439f4c6b9f423e44603c38b1f552c760fa82c30d5129e611d94cc94ef29dc53c820d03fe400253cca771fee080c8104a778402083c1058ffa94eb400c0ff902294e7080c1078f7e94e33e0c1008fa294cf133c634488b8daa222a52dc6e509c1293e7698f4503123872521ca430326061c0c88e0494872ca40c281831c1907e651881f903063852518cf4b03f238c2504ca09085e10a46f44a1d9c963d4c0c78f04941342e42188df0936f392c225903e92e738042258ebe85ab0b546e48c6a80770c8401d492788be3c72454c14901b622823b1c6a50ec521d609684b509f5213610c82390505119e107803102624fba1eac133026e04e474242cd896a04b4023802f0186501c16684670fb217141ea400f8f2e1f64007425581ba19dc2048478847b06c412a804d080a164c8a4823d18e6544a41fd41128d120be9b6837d0caa334a25cd22b072a04a409b84b883f3061460341b5836a07e240bc0cf00f9203e21790768ff7013410b807c8fcf06cc0eb45cf8b9e437a3d6c2850f5a442a3d9cf531ede19647bb470b8c0a5382176c6d705d91b7676c81891c4514169488610897712ec53b87b302be141225dc4bb14f222a464e8a5b14ea1b2c8d8887d0ae214140a887e68a0b141453386dd06da12ec53c86f90ff6296c4078a77102e287436b848506c623643858a750662282439d86b106420a1c539898f1812567c2df8a7110fe1ed440a89b724ca) (ReplayFast.packedGroup 6 0x3a161b886d7248e44923f3c7e703663a12126d3010499370e10e81d08083011c0208e5289f70fcc27d424d8c72370c12686109e33426c25a8f189f532a3c1908ac09f472a3455a4f9b970211645dd4923863a0c8c58f46d98db2248a7c8c6ad28c53a662438e989f1f1f842344f859f0a2a441908acc9f071b547c146cf8db21b3c62d4f8d8d5a1ae45604f8b88da18b42214f8586463e1223dc50f08f6471a7c1c6d71f053e262e684ba9f0b2b3418e8b2c97ab18ac39d870685b70a4416d443b88762f52376c6ad0dd93e0e3658b1e9f031d8cb354f7d874e02423d2c2870f4921a61e388689ef749dc38086250975161e2e285869d3b02f474e4ed98c9e09ecaea4c6b9db231aa7bcc29f036d3bb6304860d0cf50ea61d491fe9af73bb46bd8fb29db33b6482b8391205d3dde100820b1ff93d9e66f80b71c653d963388e0c9ea307d4772934a9e9b519c28d4f498416083482c4f47843607427a2c52b09d213dc5ba4cc19982091c16583388b9f173c7e94f418bd2179c03e4da19b4238a270ece1d1fa53cfe20093089e77100481a4f25810602146d34f238c12183433f4087810e07c40154f2181b644c2776cd7b1dd93c7e8548f3903223dc278ec52d0a562532386c62b0e1938863168e209e2b10143fd4edf85220b622c7d3c70046163a76cc38f071a407a6bdcf151af63b62006cf411ef6003476f4dc19e9a38cc0c98fb49b433d0c0c98f96860b03cc182812286ff0dfc7d38dc11f292b5656a9033070640da6a2cd45071e368278ac18703063c7a121c0d504861cca757c5bf10f11fd63fa84a3094e3aba788c3c1077e01eca7a4f03825a3c0a785c02502093c0e09c8ee29dff04d40948f109ddb3d2c0c88eec9df7121c20a946e95b75ab456d85ee9df33e047e04d259a4a3be47c6493b927611d277cc5491f1d3bd61ba810e9dd75a845124ee787d6430a772c1f528613b8606b80889dbb04ac7754edb8c9e471270fc6251c3d3b5e35788789dab1acc43cc6cb10f21bba769c6af0ddd3b3e6cb854b1a013a6632091930a1d301e19f82a51d9e3a64152862b0e1a4f8c29f81a3119619e47c893a7180d3b3e29f87431d493b360828c7a930b0e341c189850de13a661528e989d731cfc702438180f25af21bfceb907020dfc7c34eb9a04e0e2c7c54c3b98763f442a48fca91973ae44658fcc9d73152c2a690d69d67035c3994ea7882a20248814ea59fa6152c8714e99867e3a5474c851f17c93a6639f851f185213c4b4e4e958a5a0cfa747c6090c1a1a025d3c52d0a562e9a68ac005075e34546919117268253ba744d16129da44ba742c63328fd3a0e711958698ff0014218842918fd39f628f852b1705398ea4b8b989033182c30388190cf5397e00283af014e0562453c0d1114d391e7988f3f0b463be2716ced11c3606247a14e27880e5562711c40b080e1a0a0f4c1e904cd1ec620187b0951b0c841918a8c926b26941d8893484ff09f413f807c935f0a1c4d74c1196fe0ec46084e21a7ee19fa4eec31d13b9387e30e84ba8bfb033c94685fc9c23387c2214b37966e06347084b37966e3d9270fc41b2c2d38760c390ac9c33437c2a68fd29c23061c7114e0d84b21842701ce031c1a06440c98e169c1b38940ca8edc9c07399c791818f1ed128c65188e2d1dce063c7a34a319462387c0c48ed4946306140c18e0e8dbb07e436e8a30979345fc5e44df9adc63f4a5e4cca30edd0d763208bc8814302841ae43198d4e0c623bbc3e70eed072e1b281ca9be3397c7d54cd984da33624d0c12f134107e60a881f89a0f1874683487587d221d26f7c6d92bc537960fe93c890870d6c4214cdd824e337205dc0c5017537660fe956a9b9f04f4914429795020a5a607c5a1181d0ede1a083b698674ad461949f78d9a27da413c635104d134e05f84d28eef030c3bb4c978c76325a5f3cf851df2062472248dd91ba2f9a686c65d1a190ff61fe83da9b973cf47ba818f1cf133663069288980f301c7d04b95972a33626ddc3af000a098421b4da5a2f6460c01b4d859bb210bc21890689afb35f46f384291bdd35f62178431216d35de05e80b71bdd35060af853e9a3708b41188dba9a07185430d84ba99db3f4c7ba81831e7933866e284311f7d3366a658b988483372c1208730999b0304061904497872f0c805459d8b3a3e4253bca771a351676b178f02848309046a0816b0b3a35040a385072ae635da3d8c407087d16761208d4102d60904a838d41028e16742808dd7259a195c66681650a0e100c2058dcb0a8e373467686571a062e84141822704a21ec46708d35141235f40cf8d851b4e391442f820319b136160c48db70eee3cc26becd351b8a38cc3bb8fc697832f047d742c3858608749ee4d419a8209040b78dcb09bd35de201843e99db140467682409a8314042ab824103020cf4676cced1bae4b32699cf05031640da676c5571b9633b41204d2d8e4e35f2681cde519b2354432c8ba099db541c629485d90ba1bd2672c33d18a5337e05c80bf1b4d2f0e1738f30974334b47e54241848214042ab8553174254940a38dcb0a0e100c713843e9743372c12085010aae154c5d093c11b9a195c0538d3b014a3864a7f81412a36102c7064ba18a02155c0bc453d883a14f253bc0c519bd290e30296a88483195c1208ccd0a02155c0bd817d028e)) (q (ReplayFast.packedGroup 6 0x32403380630026142c00586070d2e00143878173197500160648013001600141d7893511ba05640b3921c802703247ec804f0092002c305860f0d4615ec303857d0626004c2ab85630ac2145416f917f0cf6329c21d82c900ae14a44aa401381920b1c00940c9801600141d7860f0c0e1a5c064846b081a1c3c8ca8173088a038c1ce440d801610340a580c9299e328c0648005075e376c3b7446b801610340a580c92b0510ae09e94208193002c002860b0c0e0c4c064840d801632ec0b98ca887fb10ac0619539072f49042344313801600141d78ddb0aca366a064c5630ac2032433d8d9107f903262be857b0bd6002c2b1856108162062005c005075e15ec2be858100160324032804d009e3f64189937119fe26a44de90e903a64c044ef852f1cbe24f2189c0c91fb2018c0328067001600141d7857b0c0e15f42c08397134a152c1898e5f2666142c7ec804f009a00142bd857d1a1e347c1edc58513790c4e064857d001615ec1cb89a50a560c4a1cbc0c91fb2012c02484e08193002c00283af01920e5c6ed8407296e0e5c00283af135a03246ed84070016142c0a08cab18e10e762558cbc872f002c07180c90016545485f874119fe0e5cb678d8e872f153419f40c9801600141d786070d2e032419f839702b214b428f8cbb138a48741ce81770e1d0e762bd857d185213242e18c16872f002c06480e3867e14ac002857b0afa147c0718ca30739038e6518e7c8193348c0058005075e03246ed80e31d9e0cfa064c00b0192038c5e440c98016522419f400b8d3a1a8c00580c9058e154c1cb42df9fb23662163c0050af61a5c16f846d058e14c41d88bd513950b7e7ec804f009a001434e860b08d6348c16f84a31a3e171a064c00b1fb21a7430586a30c0e032433d80130aaa0e5e5ce88a2862715ec2be8949127a170c49c4013800a0ebc6ed8013058f013c7ec86751b7a01342be8949127a13b468f40c9801600141d78ddb0096012406482c908524e7a064c049009e00141d78ddb1fb2363c65284290fd224ba005c005075e15ec303857d0d2e002c387917f17aa17ac064855f1a4632ec1638ceb05910b1e65d8005094610c40bb8c808193002c8bf869717aa181c38780c90aaa0b1c00283af1bb60b242148c7f095605dc65c42c78afa15ec2f58d9881930014005857d0af61a5c5ea85eb1a2a00141d78ddb0592004e2518d8a8017032400583970026157c303860b0cfa3224203827f0d3a1a940a381410f6e0c4c90388468027183c303857d0afe0b1c1ed82c70abe154c34e8005075e1a8c2558cbf028e55cc27289ad00250b1e2af85530c1e1a8c28a82c687fb0b2498a40c9801615f42bd85eb072e157c987930a80170e5c2be857f07fa032400283af1bb60e5c3058607001633fc67c8429059219ec2aa8cfc859315f42bd8b95172e23045cf400b8592001400584291b19002e164800b1b190e7660885c316f9002e00283af1bb603241648d990c0e182c30786a30a2a257433f8657001634842a38d490fda1f2c2bd8581073a3f54685938704510e766c38005073a58c468842c98192182c30383970aaa19ec00283af1bb6328c163c95d262903261cb860b0af6181c2be930f0bd61a042aa8cfd05920e5c2058989042e07ec03b860b0afa15ec2f58607261e1a042aa95110cae151c5a98d830d460324002869d0a0e13947f584ab195e05dc0098c7f00fe0b1c002803508d21fb43f5875f0ed204d4a9c8c74872f32c41cb8559000a128c6c943979962340439c8397000a182c3038569081a48241ff867f1976333c67d800509463282667d20900f23652650cccf06e606246b982571941138666881891949103600283af1962340439c8569197634c420686070c1619fc270813b04fd352621484689a6300142bd857d298634c467dc4a319f534c600284a31a620e3c1c88d631fce35226c5c4291b1536560748d2889c3328c34e86a309c215124aec57b0afa10ec4ae85310a4e2df2691c0051a2b128c6ca4d01879232c66cb800488d719d47ec804f009615ec2be897913822754460846a908f001401a8d011b3a348c68a800b19620fc43c78846991303742038c889fd3170c4f84fe784464e927f1d3c124593c7610f93a4926b00142bd8f1d126936462148d909b2f128c6cb4cbb997600126c1c00507ca0fb46c14ceb82ee0562658c12f026a32c265dc4a3095632ea064c00b19f203246754dbd800a15ec49883b112e911fe033806108fd35166a28dbc934b0bac4d285c313513f66033806513113b763268edc9f4710747d14fd78dc6455a7bbc6632e0d1636314862d0b1a522c3414a759eee29d26e0cdc1031a061c7124f439cfe06247004ed19da206440c58f429da33b8c0c38ed09c5b38b47eb8e29031e3b8a7ebc1850306382a7e5c66f0c213bfe8d68abc976b2ed47ca4edd8d06500c3404cf387ea0fcc6794b6396c63bfc76e8f9e862b1ba418a43dba28a0f6a378c6cb287e1bc27dccfb921b53f0e10180088f470fcc3d14fc199be3d9c6e24fb98cb243927d6d5150b9d3e8e74793212ca13c0e1f483ef216536a6018802f1b512c3e36586d7161d2d2635384e0961f1b4c5a44a8d9f462a345874e8b81c2312a4d0c65908d10f564d083d51d152d8e09b8f0296c32d8c5b0941d16c93a2e7cf8131026a3a2a7d5d57d2bd5) (q (ReplayFast.packedGroup 6 0x140e1af825f23aa0964a40444184b2475212fc25f076b0a840ab92d884bf0d7c64691d50c76097c456919c84bf029c1af93bd04be32348ea863b02b600acb0f88ad076a0d0c220869b1275097e1af8c8d04be1c4c8ea8219014e140c0d28a4302fa0ed44e24965a23a2a724a4c64f192209fc340494792fa311c4cd4943869605a48c249278096381247ccc47122522de70a8db51e5e1ddc79a489b9d7a36b476087771bfd1e2672282e71c2d1d2e2748c348e0b04444d645b18d4616c234ecf7f1c720624779460b91f20c9c1ca43c7878e17249c845d196964e2cb7c4407880e31121aac3550509161e7c88c0a88eb012c942437d8c7e161a199c273083228ec199837d142a0dbc32a826d0cae0dec1348c1d145211d4517845f03463ec4459968520c20c74500433384e60df450a836f083228ec361811106660dec3c491bc866709cc20c8a3b0cae0ccc139837d142a0dbc20c8a3b02be0dec50a86c30222195c8df8b690a6e0a8451784751452048c493437d84e6106451d865504da4a2c417936d19aa02340ed8a3306fa1b0c2e8815f145917466f78a2886fb20bc0f8959506fa4d34371889b16be307463e8a2d145e1a74382852314710cce1998a36883309cc32b84192cf62854305887f102a28dcafe89650975106613986571472310c20c8a010d720d449f6886b21f2182c66a926d14651066b12852714590a361918db285170a2c36188b706e657f4b3d8b0115f613b44f3428b8d861b5445b837322f621fc14593e5102a1b5437c8483239a2aa401e95fd17310a2e36195fd09061b0c36a88b706e645ec441878b10fa15c443f88150ff2220441086410df2340c5158a9f15ea09cc00a865f07ea47345cc936b1292327446c8151051a0a2c5c1894712862e6474c84170ba22bfc88984190e8e13bc0d0874a95eb473451b4a2b850e28aa54fca01154a36ac00a4a2b8df230c4ad784ba916f0dcc36188b706c618ac36a870d0e1e4f8c39d869b067e246438b887f102a147c5509101170522de36a871710fe20541bc88b722e62a9a45bc6d5128232745c08717090e21f42b888d902a2104c28746c38d862ddc3d28b79116e0dc4b3d8af4916f1b0c5bb88b70f4a2de4583873b16e619045ba887b110220845868a9f27ca23f451592ef16dd2c363618b77116e2c1c5ba873b16e61e945bc832312fe57f45b74b078d862ddcb53967b06c62a7cac495fd15ea1c345158b6f16ea569c5b947a58d862c345bb46c396ea2d6c5bc837b16b62de445b87a516e61ce49378af506420dbc361906706b60cc23d2cb75160e2a7c9f68871102a1adc5ad8b79064658dc5b887a519aa2bd23d2c36f0f492d6e5b68b6f16d62d6c93b4b6b869a477c5b54b6d96da0d4c1a88a2b06b22a7a5b6cb7516d62db4b218a2a96db1ab45b5862524da33545b84b6b95ea127c5838a9e893f0dd436b86f70d720a1c1a8831d2b521c042fb85f922f221fc3d58851093e0ad2583c931160e2daa45bcb6d116e14b45bb4b6b8a4e2daa5adc86b21f20dcc8e38b5a961b0d8c1bd86c2916f2db44988c9d0a3e2daa361c8b70d863a8c51583532b362dda361cc6f16ea328c5b9908d0e722db40d18fa7161a4a7436186e32645328e38882412112423407b966e8d8731bc3618b6d1e4244c484391210a92422245bcb75153e0c8c63788b703462db49d3904f06a22ddc39b906698df0dbc8ef8af4916f2dd454f8323116e3e5caca8330916f2a7c45b834f06a228ac8d98b76916f2dd454f8323209e0cc4a53939b116e0524a8f86e318de1b0c84595ef16e617145b84b0da09e2c3419094691fae2bd2230cf9b08c2117c5ae4ca18d7244341aa9374991318943804c81a40a5be263fc6b318eb0c8c3784c7186a64b0c13991c298bf129c73a4c33896a41ca608ce1d1ee92f260fa95c0973b22b43404b53908e314a59bc62f0c212cd63148f410cf52c761a8835314092c6e1a88aa095b70d6c5a649c582ae35c24d6c6d126b52696918887a93433c6484a472984c21412002c0050e5126260028f7692bb00147e54243800a090a49cc0051ec924d60028b1c924700147a848e7800a3aca460c0051dc922b60028e0c914f0014a94485d800a33da282c0050a0920fe002883e847b001411e4733800a1cca423c005115910de002843690330014b7f47eb800a229a14ec00505391fa600291fa8fcf001487e47b7800a55823a7c00523211d060028b348d53001458d408b800a022a17ec00505f91a96002950e8ccf001433346a3800a504234ec00526a90ede00283b68d2f00143a740ed800a03b2266c005099919d600291528c230014308460f800a1aa2305ca352b3e2852303cb65265e2c022fec6590731174e31489ea8b8f048c090801f0b2b01c4059458598b20f3c5ff45818c9e5ada07cc7ef01f115fe0c68f088afb0014696424b8c5e09ec12582288af700142fe44e586420de2270ce0504ae239a264c6cb0ddd11ae3658c5e888b111459b8f4b032638c2222cb371f6507b60f68c6487fb0fb41fe443b86da3702219c9231f5110361fa89a0810f0124043439d9e9a47ba18cc54715b5004e2af801286271a6c3f342df81263d9a166c69f06310b262a98e26858f10cc79d4265833a21720acc3e70599038e01785d28193193c132405780621652009c4071865002e0ce8d74800b) (ReplayFast.packedGroup 6 0x9149c08180848b06ac1228e3700ca006c0e8823b071e0232122c1ab0096385c094804f1cde0134722806300ca00cc0fe82451cd60ab49c08e01195a1f74113877d07a2136473942ad809a39140d5804b1c2e369c1198cad125509162558e01270206ae0268e450096385c0318065048a38040d58cdf018a29cc04682df1c6e32b411382ac85bf018c032823b055b0f4415541ab8546012c70b82451c02252c3be80310252013c737804d1c8a00747e18e7b035638dc9e982ab895639aa0d5c2a30096385c1228e0112961df43c980310252013c737804d1c8a018c03282d303fa06ac4a781c109b21d846d385831ce60f94ab18e6a848b0a8c0258e170252002472e804f1cde0134722801d00ce0b2c71b82ab048a369c119894f0d8a1e441f2876b1cd645ac04e42458096067412242ab833a012c66f824582d63812004c04d0096385c3c488a3001209144758e00848b09146d3802f1146013c737801d055638cc16f82ad07d60f9473d8e6b27a6555471b858311d90ab6451804d0096391470b812b1002039c1c68e2502da3982155cda71146013402587891c8a080470b812b00c60b4c0b981651cc238940738e7902261e0c1c5808d2452156c2ab8e731cee0fcca03424582e205dc49d8e328013006c03282a3055638dc0e88009048a08ec730823987160232004c0650546006c1558e3703a2228c026804b0f1239141008e170256013c73782d31b4e00bc4db8e0119ba0ab43c38e61047202340608c9f00120f9473d95671cd526de151938092770e3473042ab80960abc1558e011cc205cc0b68e049147012c70b804f1cde12d473b84b1114524ae9c08e0091db013472281ab0096385c3c488ed1c024e0415194ef0f1a1e5c49548ed855e23ae9bd8cdc900308041738c4a8fbb0ac44a544d38596520a180c045259d023640084d3011a3e4c3ee8301143a22de0668875828606a23eece9f011a1f747c94801811a3e4c0b28e9f0fbb134c253932720911f6e06993f88eeb051ca9289e301d245a48ac84c111810b06160860e8e2704dcb4d4301827a134c6a987db00ea508482283011c96034c6e893c509a61f6c0698dd1027a50848228d531c962e2c3ba4301936e412c69484d5060102de05b802f24c640a2299c4c10d49134e26987dd0e263c142538e9f2a4a129c2998e9e8f0310243fd471389a61c4c45b8e9f0f02333447647818a8e1c4c4758781209222dc74f84a3207641141f981431ea624ec81f89c502e2374401780830eee025c725876b0ee2012406688012ade1f8443a81fb08d21764909904c938b10bc476493b8f02412445b8e9f094640ec29992c691db05c46e848eb82ca3a7c45bc4a70fbb41243c0c55720951c4e2ad904a8a6702347c981430a663c1407489e322b245a446084cf209514ce0468f9302ca050c0838a1d2a9e007c99e810489a73e4c046c8ed1ba223ac0ce84d31a9a3544782904b2ad2411445b808d22da010c69987130a6603ac0b6842f0fba03aca0287808fbb217ca0282d48a6706742698d4d1aa214cc3e0c07325991e067ef81fd04ba3ff2299c4d31e0a3a7c0d188ed1ba223ac18d819d1aa2412c6a69569208a22dc046916d0316060c2178181069a0e4c3e2857110da129c25690490a66252c1518ec68a671df43c087dd0f82118c23491370c7a14ca476c4d3033a4f046a848eb89a606746a687b3067a34ca45bc3f307ce0fb4824903f20761ec626192c689a7412c26988b709ae133c3d88e9f13c623048b448b789a64124a9284a71d3d1ec6253904889a71c4c3d888b7209640dca8394ff098e22f47a98027003e0c240c28ffd14ea392c02293c10166549c6e880d1207e41141f3842f09a522de3d89037273a131c82547b1830e3d4ca83904a8e2704dc09a8129025e41248118f051d3e278c074952506060bdc50984c10c1d18ee21787768a07439c17544cd9cb241dc225907287b330cc83d432f91d63852132c5411d49097e2a7907a82b30d7c15291d504be18ec281800f014e1c4c0e3861102b20994053835f0302587c8d542658302384403c9228836706745d0854f2d0d05760ce832e82b30d7ca07802123aa4864a4087130362071c0d980a7084e0ed4113916902ca04140a294f722fa01e4092843f02ba23b433c95890d8e0cfc75285410a7a13340ac82651b89056619f8ea50a8235a41328a711f6e0b7c42f400f84be00841af83b50c76140c30891d52432520438981b1038e00a415280a7084e05648f49169020a0514a7b917d087e11b4b03800e865f1bd41c68bc0801f01e400783d9256e4a3a007c1251ad20d7c113837b001e156419787b11abe29c46e447b1817e02dc718432f9bce128c6f9400f844e15ac2a284b1001e37a42518df4801f0b7c04e8767065e404c867800f21c90cbe16f8d691e06217c5178be682b30d7c389825f2902503c01091d5243206c40148219014e06940b28d1308de10fc9e9837b06be587c0d381a506be1c4c8ea8219014e10fc6788d7f0f620f8c2a38427076a089c8ef832f02360564ac4855d113622dc09389c51276317c6bb885f094e37ca4e2c4a7202105666bf85470e7a05645179013094e3a5a0acc9c502b239fa517c201040642120acc9c51d7e3b2c7008ec51d8636bc2258158938b351c4e28a2b894e37d24e2cd2b10bd24ee10082032101)))) (q (q (ReplayFast.packedGroup 6 0x1b5443f87f9090612f439e827100c20124025806511720a0c13981f8890f013c024804b1e66384c2258f2c865f03dc956887f0ff24caa138d311232e1a542fa85ba83f33c042258e08816f07e4b7b80b70092012c138896912ae238c36e815f0a462552138c1f904e2235402780490096261c5408971065e0444a26890884e302dc28688dc83f302dc138852709ee013c024804b13fa0cbc24284870cb207e44c046598092013c025832f082a11d42b189f511a22fe40c18808890f23544d941f9882a013c024804b255a121c43e85710a1e07e40c785632a4109c605b8271133e13dc03496451302018c027804900ce27d4283865884e314b419f80b709ee09c44d18049009e012c415856309ba3fe44b684ed133520ae024804f00960cbc35b88d10dba23cc0c58e65067a37c42b484e713361b2c4c242718092012c13885630bfb057c36e4271809e012400e80670ad23fe425184a704e249f41de83b902e218ccb2a44f78092013c031803f00ce25ac4b4888909ee255c29389550bfa254c4b3850709da174486b8e7521960c94193853107ce3a722fed4510a6224ba27bc52d12d102de05b84f70bfa1e2639a80688bfb17f44b58957009e259c4b18bdf12be1714031806100ca019c67a804d181e352c1e588cf06720c8c84044f7816e1c442fe874312ae018c027804d00ce142c4b386cb09ee1ac480890cb28ee2404400895f2336168ca2c45fd91aa0cfa05bc06300c20194033873b0e6e02dc27385630a0e30dc988828301ee17f432488d10f120e241c8882b04e6207445c482b86f2207635886f08f13013c0248789207917f60308065050601240258963113a09cc2ce40b78a8e15a40ce804f0096137402480b712f2260c4a9897d0d965be41b9832f10fe221440a87570bfa505c7388975031e462c0b48f6c8bfb116c36183cb11a60c8c2fe96e0816f02dc024804f0032005c00d801d12c20de432cc4ed1ff102de0ce80b712d6259c1b98659069a0da4b758323119d1966027804b231626844ce895a816f0184027804d007e0124025806500ce3fe4197812d096a39b480490c508b620748c585f521a21964101903d016e0a0c6f59581014e2e5240ec04f009205d40b984a711352006027804d0c9656123f7c04f0092012c51847dd82fa58640c047939f423c4c0c18f5c8f13392422590428e570c8418e81ee8d8b1cac34a92b48d2f14dc28c85170c1a1a7ca1e448984f63f8c1144443927e183a1a2c9e302fd07be0f7834508864884577878906be283c312848915e20d3434b8acd2c8a1b123c4c8ef054a2b3434bc1ef068a48848bb448988860d142448acd0b6314dc3984489868a137c1a291bd08860d140f7833d0912138c5608ae50a522aa43c98ab510920f3c8524443868a07bc47782eb08862bc439884df0d2e0d8c566852315dd110e47785b1193a110c56645b185d62bbc2d88523159916c6175871115de057c29796971551110e1a292d523b90d161a2878915510d163ee834515e20d8c2214345868a0de42d88acd0e6a1ce4577852305d51f761a2837903de23bc3ee8af10c9a3e023eec34506f2110c39d87dd05d5110e38884430e7d1f762d891b8868b16c4566851f05d6195cb7b83448f2707bc477836f153220bc9b6874f03e2055c63943458b622b3439e83450f1316c48c74345868a2aa22d8c5b105d603dc4158aef0f262aa431187890b620bac47782a52c8a275c1a68ac1156a0db436a86490d6e568a3c9c5b105d6110c07b47898b620bac29b8af10f12110c5544789905646ea2d8c82b0b6246ec55445b1905623bc2a3931302be242c662947a8887110c39d8aef0b62283c312835323f221ac87c91d68d8b2b04299d1f310fa21b48fc44438e2223bc39e8345193a2b321a2c5b10e761cdc1bc8af106c655c48c586950d3612141a2853315690d1656f81ef141e190430d827311de2ad420a83451042514c32f8ae508ae582464684428b6323bc0ac453395be07bc47780a7141e24645668485082a0d14410945315ca58243298c8d0c210d1640688810a1e5c2c0a8834489b33eec73481891e4d132e6978d9f12390b7e7da8d891ed10b4e06981a8857b217405942ab83460d3cb7642458b62132c48a423381e247b20d5c593128a24d208fc56f0ada19d4aa3409b81d2047cabc85328013002404d8e61009633947024009801239740309131013639840b98e011cf2155c2538e76813706ac719809b0466059c99e4233835638cc04d816702e238041a680091cba0134722804b1c2e018c00d8065046632b471b81d1068e4b6417a8856846706ac719809b02e238041a680091cba018c030801b00ca019c1138f471a8638dc8c682b106a623da04dc2452702369c0d58e33048a026c735843102ca389479280091cba013472282a30596207471b409b835638cc12281651c4a3c946d380091cba0134722801d00ce0aac15182cb1c6e0ee4119842701350aae9c082459b4e0d340048e5d009e39bc0268e450096385c031801b1c02091471b82ab057a49fcab391271cf6168c42b961b11ca0d444ef42bd803a019c1de8e010096385c151894b0efa1fbc0268e45048a38dc0048e5d057a049c0d58e33069a013c737806505a6160c8ed85931cf6080c2d183eb193e176c04682ad8cae5ba2122c233195906ae1a6819d0356) (q (ReplayFast.packedGroup 6 0x44a0d7d4ef279a1cba0d6c6831dda22b2064c0031db102de83c844b20e900461b6896712d24d9c43e886d18163b6444e400d932214a449e40038006003437e873f016e003400187250dfa03243a2400d800602dc00680110e7e1d1439280c9809a0322008c0030f1200420aac04d0092193c1354153809e012c3508b48802b0adc4964011800602dc0a98155002a1c9419f8d4b00210556001874282a7000c3a1863700062f7ca6b85af00ca018400e80671c220ef4053843d0506336419f806300c206a4692401580c6018400c801d00ca019c4d5874317be33d44ea850b002a18dc1e585af067223a408280bb877a266200ac941003a019c1dc8ba523ea2702006c00d016e000c3a1872505d60de4008845f12cd004603180610092012c0d484ca801b27d439a8069000707e4008800306f21cec4fa400383f2004405d8015000603dc8cd887f0ff2006c032800d06360c840a9873b06d24f9447e891b03a627420a9c04d0096249414883152b1a260205dc9690e76258a006c00301ee466c43f88150da6003435886ee801b000c05b855d00c601940a983370b7e000c05b80f7233622143ab855d0aaa01241b98155001a02ecb1c4155809e0134025819f1df204b42288ee8801b03dc1b982e10a8e02dc2aa855d000607e400881550b9617240a985bf0546466c442875711021f94322804f009a00fc024804b0ebe1d743b087a10fda1e6c3be8787035a252c0d781891df25bac1cc8dfb04f20b2c68d822d02d600320d7c1af08a611542088468835f07d4026804900ce168c71d8e411c86128c23482fd1c7a109c98441ad809a012402581ad0b463bdc2258e06835b20b432286f90aea013c024804b0b523cac7078469089210b40f081ad0c05054e027804d0092012c250869d02a6168c7864155911e1cec4464015802207e405b800301ee466c43f88150da61574031804f0092019400a896911ee0ce419196e109ee12840a9c04f009a0124025869d0312168c72940158b42006c032873b11d20c8c97b8487138100460fc80b7000603dc8cd887f102a2204410882d0da615542dc85c50022054c00a88ab2dc2233a00ac04f00965b844698015122e4c4444941538b8a466c43f8815110220b4026804b12d223dcb4886b32b422604a16892506360c5437486a70ce500462e2919b110220b42d3959110fa15c401f82a30bea223c4b486b110360f34a1689810a6a267c89b95f502aa054c0d780108beb195c030804d009201949f293e3050617ce30282668b73259c4fa85b927ca23f445c9453138d16e632b85a1003601940f785b9138e121e31884868b73013c02595e72c1e25f445c8917262116be9f1801b00ca121e36085f283f302dc00180f70aba07e424389530a6a149c2d744878a6207e400180f7233621f4436848712ce24bc98b8c0b1139121e25880b701ee1c442a241f981ee02dc0018527233621f4436855d03f2121c2d785351816227c98b8531126116be243919b10fa21b460588a506be16bc1ac829313ee262a2d7c0630092012c032833911ae0d441918bb4890f266c29a897c83f30f3c0fc899b02be1fba0fcc3cf233621fc3fc8fda806f227c29a86b70a4e4b0c4524003800600dc07b873b009e01344af88012be616fc4b3896912021ab49a8938b2b1d00de001895f17be25ac0fc89670032005c00d801d12c21b2c027804d240621fc40a803712d218dc1e588cf2dc216fc2e6961b0b76256c480869523160d344f54037a4062204410801b00ca25a44978619006e16fc2e6895b11fa1c6a01bc04d009200dc136913c83f32f7c8e84003816e000c24396f713b627845fc888110fa495c43685b90b5e17d439e89df0d5a4b0c45781f911ca1e541b289bd0c3a14c4894893c83f32fe443f88150d9607e487f45f58036019439d89d50b9a26f431886c111fa17ce8cb86268b5f2fe443f88151102208436596e111ca16bc4ef873b07964f8c4ea893d0c2658122d7cbf910fe205436585ae8b732fe443f88150d96019403385bf0be61cec4ef85af83f21bb2243c04f009a2f7c24385b90b7e16bc39d88010c96177c2de86a10bea1b2407b86ad0c922fe443c887f10fa0c8c190886d121a232493b861d069a204a2fac9fd124a272c32483211dad16be2dc8bdf00ca019c2d7873c8b73013c0269580890f2f7c027804d13f2121c4fa873b06f217d4b0d85bb0b72247c34a860526224f8c45c8659ab5e07ba2fac06500ce16beafe85f4890f2f7c37e873d1002192c48f8905022225f2001c0b70aaa013c02680030e76196440095f30c9616fc2ef89050b7a1b2424380f70c9216bc440887f24ae1fe440a882b13ea271c30e86b52bd120ae41583212b1e1a2c742482ba656240a32cc48713b607e44ef44f780c6013c024804b00ca0a8c19183391e1e3c342258e0a83f313b429389770a6a2642001c0b703f2000a197c9fd04e3149c4d1400389ee1554027804d00ca019c39e832f12fa276c00182710be913de5ef853912ed0cbe197855501ee1b2c5fc888110fe495c40a84f72bfa53744ba44f797f221fc40a888124ae1b2c027804d00ca019c13885f5000653744de427180ca013c02589172622006c31888fd04e2189a197c97913aa09c6329890483f302dc2aa848703f213b41bc41f9adee013c026806500ce0cbc4fc89db255a) (ReplayFast.packedGroup 6 0x544fc83392ae62662056c8c500c201944f6828304e63f742558e92802b018c026804b00ca2f544fc83390d360c5400a401b8092006c025832f0153057c702401b8012000c2b0855b08ea260c027804b003601a657490d2807f0ce405d401b8012000c2ad856121c50026006801b17be0124004806300c2013c026803f00960cfc0348969111e277c05680af269a06a449281a317ce3bbc7e381df03ba0424086886880d3000c030806708fa193423b8bdf00ca4b1477f8abd0d8a17c437996d30a7a24e200dc00300c2019c00d86e108fa0dec396401b97be14b44d4804f009625c44ab83cf1e6204449a68908801b231c001806100ce11f457e8476800705540348003001a05540d780a9003602dc4a88271009e01244b58c230226116c29a90c9035a260a05bc00302aa00340d780a90092002402781bd0a4e24cc4978c23022614d45ad8373022202dc1bb88fe837b000c0068155035e14c4054c0a900360124004804f009a0784ac4894d0c3206f4136913d04c6277c4b4836d0e2a116c44090c9104207e4b0241bd8c82013c4b490f1108243e4892919b124a43bc4ef40a98036018400b801d00ca019c14180a9039e02341398419117e4b141dd8a08835f000c00681550036018400e806500ce06bc0f38283011a09cc0de965b117d079e001800d02aa006c0d781e100920024ac49317133e25a40899319031e428a0f0c1cf2b1227f20d7c003001a055400d86fd035e073c98b832e839f01840328283118a09cc04641af801a007403381af077a06f60308065087e3944053831e835f000c0068155003606bc0248061009a019498b9451050602341398263113a227c089811106ee225a0d7c003001a055400d80490012149c35b895502260dcc0c4835d18e20d341a888a50b16073c46b41ad835e12d42ab90da803706b44f4804f0036012403280092d4e562496288e9116a07444e081bb1fe23fcc2258962835b006400b801b003a06f40d68960837b258c4f681bd12f2044c0248009009e0dcc08880b706ee246a0dec04f0092308c29a81b38a4e265a0d6c8e3035d05561bd87790e161d3a006c00d02a9044e0248009009e012cb738f30816f429c22590a4802330dc283400d80060194033800d016e00445ef811312d232dc96285f08227003405b8011000601240278c230e4e1d62008c9fd002225aa05bc00d016e25ac4fc800300920db402681af033a193c76c8267118a09b46058353238502de00180b7150201940338bdf1dba06b44a9896700c6013c024804b022624043719701245214244ab81b3260506b6031804f0092308c29b9229035d02de032800300ce2f7c76e8063016e510491481ad035f012402791510012012c5d0818908963cc20d6c9550a3e255a05bc003035a02dc4b38113269a2402089c06300960194170832102220cdc78b40b7800606b408986210b7e2f7c05b894713b502de5ef85bf016e4d3447c8906816f01240048063009e01941708337016d06b6024800900c6013c032897d12a64d3419b8903016f0c8405b411382261e94294896c82272f7c027804b022624bc49e83cf1e6204449a688fe82272f7c027804b0a5225544c883cf1e6204449a68906801b000c00680c986c61c32008c0030c561c249628067003a0ef400c8063020a0124004804f0022112c4b984ab21650046064801d00ce0ef493f90b900223fca064c0490012018c027806500ce20043258905066a141c05b81bd21b5004602790c900920024026806500ce17c487081f907b50036001804900120db4026804b00ca019c00891c7110221fc43e882d102a044c00681ad0192272c0d7844b1e6e403c1738925100217c40f089de835f013c026804b178620dc492880113bd0326365886d24ae000c024800906da013c026804b00ca019c06481e70b7e17c437688010c9624140de844b07e6402c5e18201110e06ba0dec04f009a012c8648f37201e12d40de41e7809e01340258d3d2be60ae44de87af035e3cdc80782e706ee244a0d7c0490012013c026803f009602f42258f3120162f0c09581e681931ab441686f900060124004804f009a019403385a10be207840d781f9219211240648f7b009e013400d80651c3e074c25d961d0456243a0fcc44b0b46403a0d7c1af272107862e18837035f112c87041ad835e27d2006c36d238e22143ab887d10da21fc40a864900920024031804f00ca02dc00681ad13b6200419b41ad809200241b6804f009a012c03280670b4217c43418e4704da490a006c04900120db4031804f009a012c36581ad0d5a21e42df86831dda57cc13692b107320bd4605800d0312391a006c8af180a4b9c00641ad809e01344e58ed325ee16fcaf989de82270db48e38881105a000c08989f5035a1ac40f041ad8006510c4ef8629009a012c18d83210646249447b8291062a06b452689808227000ca21836d238e21f4436811313b61ab40f0831b0642302c1918913115e44cc47241e18c52192443c85bf0c9e19ea089c113035f0db48e3887d10da000c76c88b906a64e52089c62906da471c43f8815110220b400186ad0226192443c85bf0359044e00192e506da0f1c36986292886160c0248009009606b42df88ab27221bb4535844b079a04e479b96e105ce06bc7f982cf2172044c3e785310765044e3c1879727f6))) (q (ReplayFast.packedGroup 6 0x31944dd8b5887170e2cb3d89648717149c579436b90321e9c9b6864f06ee107c0ab8ad300250bd629282f525e22eb41c5800b104628ea17ac36b0a4a0bd41c5c527175d0bd65d4862b05e90dae292851f17250da607b862b0cf50d864118c26866f1cdc9bb433582b60d1a197c61f2bca4b5a18ac0d92bfe15ba173c4b109e2068c7e889151ddd09e640a91cc84b3068c87f931f0aa1093e6348e04849b411c746400ba7ca002a121c2f913a1002eb30815921e60dac31c82e7244244448d98361049e0cbc2ae8555001609340c088ad22d23df448b400b85ce18e4910836b232e093c19785550aba46cc1b691110d2a0d84b3d833104f20c540ac90f302d6002c13688ad04b209441218f7d0b7a2c3c19b83351b490cde30c86151cc63d3a005c2e7278243cc1b0816b04f218e41b59197049e0cbc91085550ab21574b3d833102b2195c8b891611e2244f42f5833500163f3c6bc84a91f790cd61988b950a4a3e147a7432f86c246cc1b591112cf60cc40ac83b521e609e432b86392bf23df430888ad04c2093494080a322aa15a4a78831f8b3a4b741c58df0849f46cc1b6836b06c259ec1988279062a05641da90f30516048c2a2970b110220841278167278231ac198826d21e22a3496e424fa1e615140ac831505160dac8cb8639049e3c4413c864123660db4b3d8f8322f22204410861906d60934136865f08ae35f218ac2790cae2d3c31c82f581ee4882173c2790cae2d3a13cd0f306d609e417382f52222465cac480f72cf6043c35593e506f24d4443f87b50ff22054ac785bf062a0dac17a911104f20b9cb3d810f2b1203dc9a8887d0ae21a6c001834902a2104c95e431586e213941bc86cb1596304c9b9926525ee2f840ed962d18350bf62928c1a84e309c40bf42f584f20cfa173c36b2d6a0cfa121c36b0c72465c0c080a71572090a172c38128410a9628f852b154100360068fa084f309e49f2836b04f6193cb3693e704524f04133919722c10a7659882b718550426365810926cd09fe37488c084f309e41e5815884f343cc28f852b170109c60d281048493193c14981f523be18bc59b827b04520924419801d2782183c673826682ab3a8c56c400382aa000a007c3f307ee431a001c003001d0566001815884c7000c4a4425f80062cd2115c003115107e6001937883cf000c60341e1800609fa0efc0031a25077600182e4839f000c3b141cb8006319a0dec00312b106ce00188a0835f000c4e641ad800631820b0c0030539055600181ca82a7000c64d411380064d1a086c003193102ee00187f6815b000c64b407d80061662034c00308dd019e0018c9280cb000c648406380063232030c0031915013e00182a4809b000c643404b80063212024c003190500fe0019212806f000c63e402b80060eda00ec0030ea1006e0018c788033000c0b04017800631ca00ac003229d004e001802a8023000c03e400d84be41da004c64d0c21000e00b8009001a00440018981002a00dc293853128f60132001c009001a000c024804b0032006c024800300120034027804b09ba158436e40118012000c00980110033157c2ac84748027002400b800d0006004c024804b0aca156436e401380ce018c283897d0032007403296a7258a041401f88d28023000c008862b002500460048003009e012c3838011122d005e004800d000601240258017001a012402586dd0012000c2b08565009e012c03490e2802b002400680030ab2005200bc55900350026006806300065084024804b0dba0024030800d00c6000ca10935700121c440318019002e04140bd81792d2e2332030c00d00121c44024804b11c63ae2006c00d00c202b400bc0170005018605d800d00121c44001806300c20194033847d08ee0ce40af836325aa50842a0867918d50426323887e81770034056c15f11b9005eb5383cb27c619b423f401380c2019c31b8478801b005c009800d0e76000c2b2836300ca018c033800300c211e41e58339003204148f495ff18d50036001800d00c2019c2b581690e1a463423c40178026000c024804b002e02b405d8980815b149c0018049009602b405dc4750ac2157c6fc40ad82be25b2026c009126659145ad401782be004c0a88009002e01342938954809b0024956888110fa2084436804d0012192400184570bf61054208893308da265c9f6865f04e6235c13691cf1149013600492ad10fa15c4001845700c6013c024804b00ca51e4a19899121de241c19b899b26c20c849054017933e3bec4b4401382be004c00b403792da149c4c04017800615642ad806300c2013400b801d0092012c032806708f210946298667067a1ecc92e83368027000c2ac855b015a00241b981510e220124025846d0a8a12c405d835b1782004c37f83530366000c00484570c825c2c440887d104221b432f90f5006d004e001800906e615644cf801312d2428cb8540bb80121c4400185450aa6054c2ac855b015a018c02680490096019419c83150dea02de7cc85271f0902b6031806100320d8cb53958925aa3b32009c00308da4b544f4400d80c200440094009801203dc0aa800c8013055400440158ab6005200dc55b1c09005602489268023018c033855300210026004800300c6006400e806500ce006cb5392c52b1223ec08283bd139e49fc46281bb015a) (q (ReplayFast.packedGroup 6 0x35746b3807f1966036406880e18312325203fc03f198e010c2bc857701c21d1c0c4807f278e325206cc03f198e15e42ba8147035e1fec69b89e51a2d03160298cef0fae00d404cc03f198e010c0288189031632546aa82571a4e031402f81ff04ba345a029c7cf006a014c6b084a9013632ca029c7d50f3602f43e5876b0fae1f3c01a803f198e010c02885790aee48946ae80f9016a036406680d300be349c64a8c7700a6082c10280990102345c69b8d09044e1d1c26980e1196503e63c28d6481eb158428540bd807e331c2ba83ef07da0fc41f28d611aba359c6ad814b01b61e041158bd11a2e34dc6f28d08813700fc66380430af215dc0b8816518ee336c04180e70e8d01562ae8d6a807f00fc02a88bd1ac9025e2538d6080b71bac1fb80f900b1015601f89e3024a358201fc0551a2e026c09f82fb1aaa025c6ab805b03f6080c0ff8d671a4e00fc06c80cf19de063464a405b81ea32cc01880971aae026c02a8d17008a016c6b082e100a215e42ba81e50f2e1e6c095821b025e349c0998d5d07e6501c3ae8c77017a4f0464a4133880203741b3412f813604ac10d82e10af215d402a8d1703ca1e5c07a8cb30062025c6ab82fb1aaa011402d8d6100a255d46ae8401191e0e24677412b85c215e42ba80551a2e07943cc878f012e355c04d813f00b635842b98d091bb2089c09583f307ee35746b3804d0446349c1e8822f18ed04ae17085790aea015468b81e50f321e3c2b98d091bb2026c17b80f505ba1e74402879b196600c404b8d57027e0114028875d016a07746b385db04ea591c69340f58136015468b82e10af215d42b980e922d250141518d0903fa4f4204dc05b1ac2026c65980f50952355a07acd3700aa345c10082e10af215d40f287990f1e026c65980f51a123b7c02d8d610f3a201402c8d67080a164cab38029077903d62bc8573055e070204dc05b1ac234dc17085790aea015468b820103ca1e7440280591ace025c6ab9169010f10144e881ab043a164c18540598aea15cc375820f07ee177202ac3091aaa0bfc69b830700b6358417080510aea15cc02a8d670dd6083c1fb85dd100a1f343dd8329070e0e141518cef1a4e45a409e80d9042632cc00882af1a12214c11d8c770952355c1fc84011ab63574023889880ab0c246aa82ff1a6e016407a8119022e01346ae805509a212346ad809b017a030c64a808718ed015602d8d6101ea045c0268d5d07e612c402a82170612355417f8d37061a0c1c2bc85770aea15cc13f860f22d224fc6598d09055e07043c687d907a6356c1c38c6d01b233ba07ac30d00b6358407a88c122d204962538cb281eb0c34183869901ea049404d8d5b07fe16b2092c30d024a3574063883f19dd049610b8409191e33bc05c82531929026e02d8d6107d2011c02a82ff1a6e01442bc85730136355c11e89d11a1245a40198cb30eb60abc6b6409b80b635841f4804705c201442bb8575006a53ac02f87b90fa20f4c27684a906520f74659405585fe34dc02a8207041603d46848d27047a355c04bc05b010b128c6b0405b80b6131c6b2405b8eea32cc0a084ab2b3a355a02cc3851a4d0156100820f040e345c6b38d09060e0c34221405383fe080c69381bd1acd01462bc857500b20144677812f026a04a46598d37198e014c17082ff22d2345c9e7808480a701446778129198e04bc65981351a6e04dc6b081250135014602d80510466331c09381651965014602d80511a6e04c40958cb313c6331a028ccdb00a232cc0938cc70266358402d805303ea0912029c05b0661014602d805500a601442bc857702e231dc04189e3198e04b40738d610e8e1d9ca8b80971aae10bc44885611ab902162bc85730109016e02a80590af215d4170805b1ac204cc09681391966331c69b816501d20bfc1818cdb1a2e07943cc876903c5021615182cb0109078e0b88c770106025ca8b8427085e355c6ae8f3f0d49016e170805300a201642bc85770aea016c663812719660be468b81e50f3205940f142f980b6331c0958d37024e32cc17c8d5502ca064466d41e399b6039c3a4808301e305c463b40858382342202dc2e100a6014402c85790aee15d40f18c9500b6037c07880e919b632cc04281310e9234dc3cc82ff03ca345a02dc2e100b6016409285790aee15d4a34844722b212c42608d5b11820f4c3ef879b03ca0f1a0f1c05b00b204942bb8575019a4f6ca34844722b212c42608d5b11820f4c3ef879b03c60f1e68b82ff1a6e45a40988cb283c715e42ba81e2877736840c3818d1c350ee6b7e8c0a871759ac31681ce86d3068417842f59b6e369c0c48dc4851f313c9628c6481430eec17a83b9071614341e383cd01ee160c236862d087a394405086c71d1e3bb4110815306d20a3cb8781a502e2547c7a791df0b2d0a3e3168ae1051e098a1b4c46d0c5a05d40e7856f01f719d42a240a1883618b4050846d0e7650d48c683691d1e1a6434d817502ee05bc110943b0ade2b84a4c81e129f2050407d8012879b0e2c17a83bb078e02948b18818878f0bd41dc838b0b0603dc4e143bb85ea0e2c2c183b900165b54b8143b98a3e0cfa031c06310310ede07b874287170e2c17a863706c64b5407b8b388717149c1c582f518c62f641db815915124db40a88cd5226e317440692570b810ede24285730df6) (ReplayFast.packedGroup 6 0x3c6c0c18f6300aa426484f83e707da425c3d8909280a707fc029405b8126015e02b92c11f5d015e0288eb50956424c20185b280ab00fcab48bc080a30154028909901b6050ca8e909e80a3015401f8f1b010a3d8c02880cd031e3982028c0511cc202147b1803f031e3c6a028c051010a3d8c22b805b00aa427c2ab817113723784849843f1412020c06183ed2a722c1c3b480550aae05c46f0802f028600fc78d804302161d6c0fd922911660044046840b1e91014602b909d07e63784061842f010a3d8ca98803f1e36010c017812d0ed61d7c7b1803f1e36063c730803f1e363d8c02881912119014612b825d00a2023202dc05b2126021c251909c810f021c27e807510ea0152043c0551096427a02dc05500b6021c049c557213d021e448805b80b6427a042c16500a9016e02a81651ec6015c6f0802f007e3c6c84e812d0086063c0c88e61211a0214043855b00b6426412b876b0186097404680510ebd021e45b8054810b0f8c1f980992131016e041855b2a6e426202bc17100ab00fc78d8faf00aa015c84e803f1e363ebc094804301d605ac6f080bf03162f04846956904ae426404683f3085e0e4482d94051fda0b5467440579f5e00fc78d805500ae424c201909f028e05ac41a87dd0a0e427c26286a880af3ebc01f8f1b00ae427c02d8553213210a41f68faf00b200fc78d8129008637840be87dd01d607d40c58bc1211a095c046839120b60afc08f940521420b54106885e80b70cfc0a38faf0a9a533c84c405782d601560c18f6280a307fc802403fa13e0154043905b00b63d8c0428557098e0754a7f8eb502624aac84b80472a1a426401f80570fb6378201fd05b0402082c1078051200a40cc850803f2125015e02b8cd32125021e423869b0126021c8464093a02e0d22043c0871cc2016c0c98f6280b70154a83816500b5021e02a93cb108e1a5409e94f32782553c0bf801f0d4901567d780852a0e3d8c02a905b030a061c730908d04ae01fe1c8808c80ab0214a838f631f5e015403f408580aa549402d407f830e4e748464051a0b6081c028405d894e3ad2028c0511fd9015602a84c700b73ad4253909c80b302fc05c8de12782398202ac13b01d2133c08d827f22d1014e12e900480a3416c100820b041e401481980bd214100ce201805100aa00ca028d2f90aa642641fa83e72142425c261954680673c6c02984b1029a3ad4019840300b2016c7d7805100ba07ec1028011206603540c0405d9e36049c74582e1178241b4966405b829a20ea02cc14d080620ec0bd40558806541c2638e2f02f6131c44a40538806014c0a3850680a7100c7178faf00a24bac75a81b920b649d418b823680a3031c05f80b9213237847308439059100fe01f80e901d6094c1288e02807f06f41d7942e806b2e0c2938baa804f1bac6a74015843a164caad93d2800f001c6598097006a355c02a840100a601fa003c007028e031402a40079ac200540038c76802b00fc663817102d60174677400780aa00d46ab8093000e342400a821b0169005604980071a12035c01a8d57007e331c2bc85751a6e009c00a8d6727a6164c01483a507420b0ca308a691ab6183c04383e9010a26343ef8d170f36279200ac0d9002a014402d80590a9620c404d8cee804f005401a8d57007e331c02185790aee009c06f80eb27a6336c6b380830e9a016206bc055006a355c0fd80b51a6e083c10582011ace349c68b80bda7a6009c11e40b5828a5014075954d02f9001e01a8d5700aa10040038205040e349c69b80dd03f1001e003854b19de059406b8cda800f036402a8051017a359c1fb805b1a6e02d440180071ad615646b240b5802a00d46ab8055080200fc663804300a21d8464f80b503f2349a05ec01500aa00d46ab803f198e010c2bc85770aea02f469b80e119de036c0a181651e2a336c68b80e70106589c6f240e180a6015205ec055045602f206bc0351aae0154200803f198e060c677818f1aca325404cc55b0fd5005601a8d5700aa00c465980331a1200bc63b80991ac2035c21c85750572100401f8cc72abe073479f93b51ab6005452d8d67096a34dc375897a8133035c2008147039a004202ac0551ac200d46ab8d6501c202646598d6b0aaa224204cc09923cd03869e0809919de00fc0708cc6813300d46ab80551ac2052c201883b1ac901566ae809919de036409280f107e601442a48d6501361ffc02a800681e300c401780f1196502660928d5d007e331c0c18cdb02d631dc04c80d9806a355c01f8cc7096212d49638d5a813300fc663818b1aaa062464a82571a4e153c06383f300a21a342ff86010d1200bc217809907221f843e887f108c6103404284fb08aa1bbc40a87e2810b15dc2ba84b507a500d601a8084817b014c677407f99de052c07a4035806a12ac659405d8306336a01ac0350aee15cc0a3805d1ace0fc41d980c500fd01760a3840b017a35740268d2700ba34dc1c880f519dd017605e8d5d0aee15cc01a805d0766051c0d980d7086231da062c4071ad502f62b98577006a017421483b280ff10a46ae405d828e15e42b9805d07da0f946ae8d5b009a349c0298cef017a036c3cc8bd10f1e34240df822f01e1014e01f8cc70306062466d9569192900d601a803f198e1f543e7879b00a633bc06283e300ba0fbc1f683f11ac2))))) (q (q (q (ReplayFast.packedGroup 6 0xdec91482d0816b02d41a241b186e20c8437841af846653c42b541ada6322eea0d5c2952b7a071416b8215179105fe18d834d071a0dfa0a4c35b02ca04a20a1c65504d104fe6d083bb1eae0614727413b87b23c4a09cc37f204e0e0c1c49014826b3b447ab88071f2d04ce6ac81890afd04c67ae812f9cb206147d0412985262f3a08fcf5d01f339640c78f1281d707d416040db9f46147204dc0eb167e026c5a180f91632036c5a287351a7d036e0758b3f023e2ccc04d8b43001612ec31593e316820aac54a409b81d62cfc06d8b2702522d1408f809a825303ac59f80f9163251042918b328137026c59940db81b614b459940db81f22c640758b3f2882036c5a240f981f204c45a080f901d62cfc0978b450e6a13c4315854709621c242808128825f2d040758b3f0c56174419193e3152904a65a09305152903e659980eb167e047c5a280f916861ce406440f981d62cfc08f8b450e72149c2d88b2681d703e45a28129025e2d0c09980eb166504ce098812f825203e45a28135166604bc58c853b0a3e2c9a097c135166604cc57d8b4101f22d1409786df0ca225bc3e3800b079612ec54a8273069e0c8c8f1413582662bec5a0812901f22d1429c87372d862c641208a95066213b496d413381f22d1409786df0266202c5994133a1e6148459341318a5a2d0a097cb3d0c7e04a407c8b450cae2d042f585c50d9a04bc09885370a722c9c58c8c47161504c65a080f9168a195c3a2800b0976469c42288152ce25b8454a412f968204c40978b332cde068c3aa90e4825f04a407c8b450a6e5a9c0978b2681d714dc075412982522ccc07c80f701f21cc45a2413196822a5419882a8825303e45a2812916860d8c8ec412981f22d1491b85470cae164207cc12901f20f2c57d852521e62c9a094c129110a1d5c43e886d152a4fb45a1800b168212ec1918273069e0dcc1c940f981f22d0a094d6f91681047e08f8b27025204be2938b4282531cec064411f81b643cc5a140f981b603ae2938b2681b7026c599964501762c2c58c84bb0d6e1924617409b8136148c593409b8a8e1c440af852f2d2e2bea02dc34b02de0d0a024c049025100c6093803080930014711829300ee1a0c0fa804905b2332c07c4049828e560c0a385070cea15b2002c12900ee0a4c0fa8005009219d470c833e809300142808128800b4b840ad8293025207d403b856d0cea036c97080eb000a00a402d80490929016e094829303ea01dc2b6867525c2456c2be804f0a890016149915b03ea19d40758013000a108400e857d0a890016149807701ea07d433a8895028e26245848dd70022215404d8e8700b61a7c2a29557000a18bc08f412980ee044a092c25722b5036e149966b05260d248ad807701b6044e2b78c3b067d036e14982d901b607d412b8675202e37e206dc29305b203d406d80f9a3be123a06dc29305b201dc2b78d41202e095c6fc4077824a036cb42807701f2079c070856a81b70a4c06d847103be046c1a440db81b650848988112824b5a1403b81250ab21cfc879853e824b0494336867900ee04a45a69525063e04ae94887e8825304a4239847101e219e4332829303ea0d24ab4812b17ba099a095c125025211b4239847101f219e433282cb025640d459b8c7a825740e43fa838f049904a6b42873f03ea55c49799685104a1cfa092c66d2d0a07d42b28124823f074c5e44077852659ac03b410b852607d416b8bdd025501de03b829304920d2203bc077052604a408f810b025e0b5c5e492b104465942097c129023e042c149834900ee55a43278293069203e40fa82c71992099c07a815f0261047e149834900ee03e40fa827f0fce04bc09881c3023d04c6032942104ca0cfa097c27f05260d248ad8243025706dc08fc15b006d042e33382930692193c30895690be6042c08f8bc8825319b433c8665052601dc282812900ca042c13341298cda07d4092c70f0e7d046e0b28c4104360b6203bc2930692046c03b91df1792047c081864f05b20524ab482670cce09ec21a8180823f477c149834922b609440d8912f178a09240e9411b80e201e414981f50cca19e43368113028a03c416e83490f6e02cc13381b1225e00dc99b411382062d3207cc29301f20b640a682dd043606b207cc147035a0a4c085814701f2193c13395690691042e10a821105ad03e60e580f5843e26c2078c32b065a0042074c339242a580a018c04300623462073ceb705623fba071c43b05bd0386b12854481bf019c0108ad303e218348a582cd0a29036633c884c81af149456540cb8ca643da062c3c90e8902f62b193f881730d4439e8032816b08cc4f18180815b0514af6409b9ca2044a04cc363154e449c55285cd00aa002c500967b09be2a2c5568641288d00160af85450e5a001494b857c812f10d40bc4093867a3812043c4a71d750216326838a80bb075c112405b89220eb202cc6d71021015e3598c56801f0fa400740558d621aea029c3b5108501460568158809b05146604045808a038a01fc1bd009a159a019c033213a014402e403380ae016c7d780590a8e00fc78d80511d6a049c01880431782060c0c58f63211a427c02a825721320234029808507221d7c3b0905b0fda1df4255814d1296424c151840300661f4c7f690a104361034065842f1bc1021602d8faf007e) (q (ReplayFast.packedGroup 6 0x3dcb6286970caa14420a5c007026e286c09c8a250a62149c50a96f3143104e60038a25026e286cb228527143104de003852d1449028600380a0805b00b412341298dba1114634871f124500161b5864f2c9204dcb729369000a0cc405b906f0956128c756907f028e13f40f040b7800e02da002c35b267a00140b58128826f11b4b728137027215bc0ba84de8273193cb24862d08da04dc9b4813904fa5764a35837b0c9e1cb427195fb0d2a26342cf9498826f4da432781368273193cb24827d02a64d342a24137ac9209f42a281528267193c0f081e88217056c96c40d78d46583202ac00702222d62023c51f1409002e36b935c800f001c19f851f000e035c87983cb2cf2002c02a966f0d622b4408581b1008d042e3248aae801743cc00581ee821319145dc40d7800e0cfc06b90f300aa0a9206bc0072ce22be2023d67b1521010e0238043097903261bf813902fe0e1c1c89024805707d4751802b255d028632b80c480ab001c02a833e813704cc7718e29032a3e5a02ac51f054643cc005d5fd0016001c04d80a100aa305419186cb18722164b3d90f926a22c9a050c00714c20c8c1b9810880ab001c04d836300aa0284b3d81bb069e15cc02a86f9000e0cc47c28b2d1fc21b5c143869303b21eb424c90bf20a902860dd834f06461b2c61c886110b6495c3d4910b09560aea04dc007067e59ec14e837b000e0cc47c283630016472404d81392cd61a6cab884610365026e1b1800b2392001c94e96e91d564f2c0a1409982e6021a003c337000d014e83c842f1bbd00f62538fb88077050426381ca8033437c21490c0800f00ec01e80530142006400386fd051e0adcb3d809a80a7001c01d803d00160d8c96a96b501ae0db404c80330a4a1b2c005803d0032014c1a784bb038a28d204cc1ef006614941a78a36810f021c494403b801643cc00c80072d4e035c1b192d506da5ad404c803b185502660648ac915a202644da8aca8193032425d834f0065032608580c906461b2c4bf942914bd042e0e0803281db193c5ce40d7800e0d8c90740c986c2299201dc00b0076298201fc56d0ace3a3c776814b007d017e6ef843120dd014e00380c9013100f600396a680334b14003c0f706c6002c39d918b007a12ec2b98019000e55c434c8379079601540f786f923be4c4c5118a612b3e1b5c14392fc807b0064003873b06f20f2c0f7918b0c8209ccad7834f23d6220492b879f10422fa422b803d2cf62d0201ec1bb2216588c11a403b83de0de4ad7967b1659006601d8019000e1cec1bc864121e62e0c8f5887d0ae22d9489b815123be236432c8b0080771cec0038379003243cc292803b2e32210201dd6df17790066003800b003228da016c0f51791006629290f314c1001e00580190e760d8c003918b09761b2c8ef8a2106e200b4506803b0b7e5b8442c90f9007900ee1b886cb007621fc01ed1790c92291201dc28706e20c849c68a7b0d5e1b2c37c87b5102a00f41778bb1267212ccb52402da3be28841b8918b09760c849c68a7b0ca61abc45886cb27c6236414980ed0c260544528935102224d84a3b887f13e204dc0d084f30f6a1754178401980160d8c8c58007097600ec00c8373133a00b200cc373003100ee1b1918b000e12ec0fa957106e621eca0e88810e420cca016c87b110a1d5c43f8815110220b492b82e10d961abc30a85cd283a505c4f3860b2dc21624136827707e6274c01685a714150066a0e828d12fd001e1b1803b2cf6089c39d918b000e07d49f188d92ae2181402f80ed2b360064357836d27c6184c149918b0d96043c9b3947713e20fdc2df85d521e6566c1b6936710fe1ed408788d901ae014a076c6e50d52207c08540d78a4a0a2a029c3210b420544365899300a6056c0638be102224d8427a8368818f58b4a2281f307ad00668c5801880bf017c39d80072b360db49f18613052600ecb3d86cb018e0c845a38fe90e29031e003959b06da00ec9c6873b03ea55c45cf873b21e60bf202fc73b000e07d4ab8918b007600665cb90f30a4a304a003c73b231600ecb3d86cb0df2001c77a805f0032031c191834f021e0a1c06b8c3f0e2a512c43f40d7850e0d3c19186cb0df21a1424e87ac818f2a5c56e8ae306424e3202fc6af0d662b7200cc73b0076462c003967b044e1b2c329810f00be1a5434d87032c120d243088151081e00640638acb2362121440440c786421b2c37c834f1525001e2b98007069e2b7202fc73b2cf600ec08795710662017c273947680bf0c848c586cb0df2017c5538b97069e031c342405f8642462c365805f0dca4d9ca3b888109da495c55f8abb17d9017e387860523161be402f8f4f01da041487996070b6e076c06b834f1622031e24b905480bf187c8c0832e80771cec0e9803b21e60c841b882732b3e22143ab83990c8222044108be9018e186c3658da50b8a175c2ec834d231621f42b8887f0f6a1f944bf95af044e017c46c83cb02a207545db852516c10756b6f913716f9017e0cf834d23160dc40e088db11be0bc402f8111030606243e8841707a62e2455941d386e609ccb3d941d2bfa026a0e6c3231da9072e9af81c7aa4a05e20e2c2a722f5070e918871683830d348c581c1069e2b240f785cd1595070652f8f8914c106fe04183fc837b071ca27869b281506ce2f6883d242a) (ReplayFast.packedGroup 6 0xbec01b80f7006614c451d930d28f61a6434f81690ada15ac7e9956901ae5b8a17dc86b21f2011c1b991c723e614b452096451479011e023852700a20dcc1d185270d6e011c028837305f600dc29887010c7a28b42fb8a5f08da29849d586cb22f20df443f43a390d643e48e38a3e873b11b40d381a502ea4fdc12f438b86b600ca1bec8150c5a193c1b5963d026d011e12380470a460cfa023c047050b057c1424135866204d2023c2fb008e0d4eb7b934c808f04dcb428a0514c2011c1238a58863b068c3ac4047863a599c01bc047048e0d4c0bf80370a4e2c74530921f267a055c0ad8137064201441b88465149629843568a3f0c9221e429885bf145a031c03e8a5d271a12ea1a8c04904f3052499e40378a4e011c001817f006e14c458d40379d460db40bf80470526042c1a6921f03560d64001835104f200dc35486e50a622e0c5ae8b7d16fe27dc8e342799d460db40bf80470006487c1a88f830e2e14c443f8af7170609e4361435182fe0d44293805086a3091c023c04702fe0bf214ec3190a522962023c047053a05fc1a982fa808f05fc1a8835302b2011c181431f863e14a42978ac6853b0a747514281850248ea154c17102ea3b7a0d7c1af1bf109a688681ee82fb05f4134428586f60712134c2eb048e300415482692c4a149c5f1426986e60aa40f78f8d093e2c7c66a837705322fcc9ac86450da64804529417d8a5a0aa2082c0c50cba1d4c2b640eb82f205f407581048367091cb3e934c801f33cc0d9800f21b1091e0d196f70eb1068e1bd81a32dee1a8432a8b69048e0df4142826886fb4f2c9688d0c8567419c78b818b1f490a160d196f70dc21b8c8db86a12cd64b440b48c5283a7419c72e81951e2d068e19f8285034613a40e941a38d425bec159835b03461b8c19882b306fa41fc29682fe86fb1b8c370871d0e3e3f349be81691e3d0ace019871d21350a16370850080930d6c02442478dc61a84b41833083a7074c37186e10d420decb358b6906b605a419884330dc21b8c8db82471a1a4b4437a42478dc61b8438e96f7162e0dbc83241d3ad0a1b8415982110d425bec37082b305521acc37182c706421b7c12386952cca0a143e381e90f564ae435e82430ba6074a159c2b30dc25a147c686e308661a541be838b2cca1f1c3e2886d0e0232247bd861314a627ac501438b86a60d44501437dad0a1b840ac852f0d850ace37086e32d0a2a3c1a882b3050b1a841af828506850ace37186e10d4259ac5b4835b069a10cc7c6815f056613e42918b14856732242918a4a850b1c7c019410d8646420a02bd5d90219014602b8ad106b6088c159864f06fa2e1c0288a6506a60a121bec53104450ace02b8ad126760d6c11183b700660d4c532829d0a622e1a14ec44100a1015e02b8a6506be088c1a88285870606e607b803280af088c1a8838b10e21eac11381b916620a1c18e82851832015c14e41b9a3be0d7c66a8c2106b62b44159822314ca0d340dc87ab13f50ace1118c19158a30aa0dcd1df06b62b441af805703710a761118c2714ca1ae4598831d20c506e61118351184e29941398c2b06fa308466a829c80af299411186291856302c438881500ae06e414ec2a3053906e631487e926da56ec913815b02ae308400b86cd1eb656b4b70405794ca088c6158c0b10e2205419183510d720a8c0dc948300ae0acc598868f2dc216fc32787e924ba4a44186867a871744341114245850e4ffa02ac05504890e1e3b883f51f1d0e16785806687070b64019437f8a4e5c421b4c16d028a03ba1b3c35b18910b16162962881731adc7bd4007800e02e21b1c00724990d8600383fa806b001c01a4345800e1d2a19cc0070b0907b600381ec866f001c775432f800e2e9a18cc00706310cae00385ee863f001c5514317800e1f22186c0072da90c2e00396be860f001cb4f4303800e577a17fc0071f310bf6003876e85f7001ca0a42f9800e4a1a17bc00713dd0bc600389f285bf001c47842dd800e23d216cc0070e7d0b56003874485a3001c62842cd800e2482164c007165d0b1e0038b208587001c5d942c1800e2ada15fc00718990aee0038a84855f001c5d542ab800e2f5a154c00717fd0a9e0038c34854b001c6144295800e2f92147c007183d0a360038aea8517001c56b427f800e30f213ac00716b1099e0038c5884cb001c5aa424d800e3192124c0071721091e0038bf4848b001c6014243800e2fea120c00716a108f60038bd28477001c5d74237800e318a11ac007151108ae00388ba844b001c5df4223800e30b210ec0071849085e0038c54842b001c54d4213800e2bca108c0071585082e0038ace840f001c5084205800e2b9a101c00716cd08060038b8483fb001c58141fb800e2aaa0fcc007174507ce0038a3883e3001c53141e9800e29520f3c007148d07960038a6c83c7001c53e41dd800e305a0eac0071735074e0038bee8397001c36341b790ae54ac0db41c587460e741a5842108460706150801283670fd41fb8ee6818b001c062415382761374361414b841e080c34e4139aad24f2c2b74137826e286c0a98a210272289c07b814a8273001c09c8a17144628942938a190ba20c8cb1289fe82a7001c512852714321adc09c8a1702a60dcc36a969302ff0d340274153800e28942938a190a62285409b8a1b144e))) (q (ReplayFast.packedGroup 6 0x594401343f19032009a1f7c59b004d0fb6758802687d32c2401343e7a29a009a114c229004d0f969b48026862f0c5c01343e3ac92009a1eed70f004d0c2e32b830a87b756c401343d9ad96009a1e9c723004d0f46b518026879b270c01343cba9d2009a1e4d5f1004d0f1e3f48026878b56ec01343bdac7a009a1ddc6572c010eceb298026875b1d0401343a5a8d6009a032c065004d0e8eadb8026873b199c013438d8bbe009a1bec5e9004d0de62f3802686cf179401343638bc6009a1abc677004d0d163388026865f19bc013431f8cda009a18ac66b004d0ba6334802685cf198c01342e18cc2009a16bc64f004d0b5632680268597192c01342bd8c5e009a153c62d004d0a7e3148026851b195c2f6427b84f6009a145c679004d0a0e236802684fb11cc013427984fa009a134c471004d090e3408026848319fc013423d8cfa009a11cc67b004d08de3418026837701540dd8ef0843b302c13441c1853e070210bc6b917990316062831c83a32c7410541c9806e0d5a0d9c2e903f506b618f828a826701ec099411b82d2046a0aad63b06c5050e0af836681bb0dec0a140d981ba03620a2c6d50d9d04e6b7b943c822300dca824101862a0a0a074c57b0579015e31981c900ad039e01b8382804f009c29680e70222043c080802701d247ca073c0e70222009c2938be08223043c08080270d6e057c02780bb069a044431295ab171d04460238026821f091c19f4101804e451cb1280e717fa009c35b8aed009e057c05d834d038a011c312870110e21ed49b28377021d039e19f96450202039c6138527004d0406013833f2c8a149c08080e990fa21b40744101ac8a06b2074c027006e0cfc9ca804700065b42073cc1d067d009e01382a70202147c10e4027818a009cb208027269a039c0138111051a0de4191823706e64db41bb91df20ce05a409c80e9022e314a088c4e7051a0de419186b3004e4d341bc82370d963202013c23d048e08dc120932f10fa15c443f8101043a44dc0a883790d62205411b82410da2040410e933d28ee563c1468331004e26ba080c15f01ce044429a81012d2e039c0888535065e0a9a088d25501cd0406073853b018a4b22073c0e7048204040d98236820308f412186490daa0dcc8bc887f0ff204047ed83788203039c120824307860f3c877821681cf0b8408080e7046d04061bc84650485039e1238243068a0de4153810f02220b541739325137d02fe36586d502f902b672a8f0f03123e7204ac1fd0476222c361408985260b5a040cf431d21005e00b881880c702040b58062810302b41a68181015a3ed46f180bf071a419c04481f5054608e408082cb1fde574c0738075259a399c04080950ed61e444a79007126e314a073c145043e205c5a990ac81130224056c16500c502267da838d20ce02b4031c037069a456c0319067230a0bfa031c34d0472456ca408037043e05540e880e7040e574c06a808900c634ea0aac31b069a46140aa423984720d3456a82791f6908e611c906685a309741a341bb85a208d40dd8212851707ec105852105150d56629950701c50cae21b94cc863341fc76290cf08ce4392187c0dd1f590bee7ba81911e7903060608ce2853b42b473c81951e7909e613c81e586ee079213cc2790661079614c894283ab1b0c0ea927718162e620eac1d5040607e422682ae81730c6405c81e484ef08b4656422f9a7255a453b420d8dce16d2082c1052c4a00ea082c15f049a0bacb4b852f175900ee126803b150e000c05d8bad0a52014201dc1ef00762d5c1438597049a1adc01b8c8910e21eac1aa8c4f020a18a43f481ef16ae165c12680370d6e322443887ab277221dc3ab822706620dbc1c9826d045e0c3474784351bbd0416126906306f100ee12686b7006e0a648ef8cd526da0ddc02d835f18b605a40238625191221cc410820d018a0de4139863f011a550490b8457020a15bc01d824f98a6094c187420da6da057c028836b2b99067e605804682c7058c3f440ff806e00ca073c0e7006503960af81c481730a741954047808e0a1401b86b7033e14b429880b90c7a08340728a6f14762a0c07b965700664f040b7839d222a5c3c70286990d3e035a072c037008e067c29685310d6e083431e80e5146a1b0c36a91f3090628dc43f846509da1fe409b84b723ee28cc1e78a2881cb011c0af8037033e011c29686b7041a18f40728b3b14a10396023911509021a6401b819f06e602e435b87010bee1a1c442875710fe1fe443e85f90c2618f493b86f70daa12e44278b3b102a1fe41b98a4506f217442769611064a447c7ed8c750db2039407f83c50efe176a106d645067d067e29682fb008e0a145379645006e0bec023828514de03dc01988c310e21fe4439882114ae29241be824f08ae154c2ad8531147611b454186170c86197c32d820d04ee0e940cf808702da0e8c5ed419fa58e10e498188e1033e217c1fb83eb219d0e9652b810726562a1a1d1c4ed150d093e023828505f621c43fc8a57149203dc439882d006e00cc1be83a30ade139c36c8a7f0d6e14c451d83a5087e05bc9e091151f8a093a1d2c7f914ae292427386d914fe20549638a87267243bc09b43a39492295c0b9816902ea155c04392c70a6228ec88a96552cae4fdc34f8633150612ec4a295e70b6a29fa1bec047050a) (q (ReplayFast.packedGroup 6 0x2cc2fe40d980ce0084012811d00e202ccb06856b0ad2037c0918309244e036403380250246037c010811d00e202ccb06856b2a4a15a418483050302052421c828a829305242b540d981b20526050802681bf019c01280df024504be1b9836f04e904a61428e95067e0314094851f044904a61bd812f025205248ef851f06b6082a0a4d33b042904be132836b1cf904a628f82c919aa0dac14782010d9a1164b3782588243003417e4113869e07c2085c42f20a5039e141825f079903561b38363002103062b780d71c09022e0bc823f062a0354399808b06560012006c86302be003418e872503890036a2682d502be039c085833f0182044c14b8c0d016e0cc43048f5d001a1ca4097411385aa057c073810b28f60cfc06081130dba4e7409083810b9e003409480b68227057c073833f0182146494888ca82172c948758d7b0b8e1112073c15f0182145c28c947b22ba124c2119469067e553c7a28f711e72063c73a40dd86760372060c15f018103760e5860e81832fac28040a382f208fca66409f8c1215ec026408185b2020204ec0810aca0b62040c2fb215900769b6801c80ef0c7c095406d85b233b2026d291082500d672c906503263d72016c0f5055900ae01b835c803b08cc93491ec8027397483381d3032606347b082331f49001e00392af06be004c0629595057a05240d5802b0091004e0038a1f06b20d7c8ad92af076a004c00e806d06361d9401680a702d6059c9e080a1010200d40aa84ad01fe0c2ca16402d86be001c8ad83b500da1d941518227003a028401981c90f7e1db43de877b00264abc0268257005a477c0a4404d8066013404680c11b5e252c6db406d800e0a8c113835f003a028401981c90f7e1db400992af0526456c1da8b4d02ca05ac8ef89d9005a095c3d9402d9f82027417a401d800e4abc1af801d169a05ac125401d86be001c03b8359255e477c13d83ad0452116c0d593fd003a544435493c10b56009a009c007255e0a4c1ac835f22b60ed4b2189d90292004c114802d0142109c162806d2cfe598c089406d94123384ab4815c8027001c957815b076a0d7cb2181ab002605248ad829313b2109c50f8359014605ac56d806d04364ff42478a790782037403b83ad08b64b347be83ab2a22296c04f40dd8142021a04fc0770a8a37c42ce84d9071e10a47e44009857a04ac221400786be001c14082bd013e0374946800881bb001c04f827b01b9027e05d815906a6001c05d80e702b21b2c08581b90402121404f82990735027e0ac820103f60c8c0fe828706e230240fc82cb089a0d7c140815904f608a41d1809f0ba206cc36141b98216039c292800706be477c05b8229013e09ec1d183ad01760a040ac85d1052a06ce9468425004e0e9c200410b8a62039c05d815906be477c2938aa1093e2bda073c0e706be477c1ff824c81cf0d7c07380370371039e1af80e6800f0d7c06283fd000e590c0858159055e02ec29282a4821710cc1fe86b3016e50b405b8461086602ec1fe8159021614940d9410b8b9a16fc05d83b50592077414383750c6a21ec1c9887f08ca042c3da829505da1b940ed85bb037a0f5a230c43307fa1acc0ac80b701760dcc4c785c503f214941474433818a09341af91df018a0ffe15b827487fb0ff40ac81fb01760dfa1fec35f07b7028407f437f8a4a082a0d9c15903661ab435981fa83670dfc0ac832303650dfe062815906be0dfc550800704010dfe1bf86cb02b250b42df85c50a4e0c2c0fc84850c6a0e4c1cdd35925b20db40a88ea704050e4e34d86a122310dfe062815906be2ab4003823a86a70dfc188c2a50a4a0aba175c867057d00b61b2802c849f3c1c7aa818f1c99087e10f833d2ad2314a10fcced043e15145038330843f0d4c1984101844e09cc062808d051a0bac1bb829926da055c0af8169049e087c1ff891118a60d54a798d29023a040426d424f851a093c2d2831103d6094c1fe891106aa15bc2a042eb85d60d3405b822704e602341468829018a0dcc1b78275043a21dc3ab839b0316061c78b925f1ec10bae1138273011a0a3441480c5069a02dc833839304ae0cf43e387c50f8639747b087b510da43e40c7821d2e16084c13a89ad0499068e8d491ca827304ac1ed40b7816e0bfc17581a308c204e42968a4e85d7165c17586cb064610cc3248a8c88670dcc39582ff006e1adc90095a3026e188c0ac8a8a85d702dc2cb82ff151a10cc29682ea886707bc17f964508664ab443e886d221a118e05d804688c3031416a4027ad32009a062c6570189058e0b18026802f005c013445f8912009a024c049004d0a06140802686a30d4401341338266009a002c005004d0dae1b5802688b71604013403f807e009a03bc077004d0026004802681b7036c013412b8256009a042c085004d001e32b800688a7595c0134451adca009a080c65702010ede32b83b6889b2cdc0134449acba009a223d1f7004d098e131802681db03b4013425f84be009a125c24b004d110e76c802688833e2c013443d8b1a009a21dc95d004d10e632b8faa886f3bf401344319dda009a1d4c3a9004d10b67918026883f388401344199db6009a20bcafd004d104e7478026881b48b401341e183c2009a204ce83004d101e711802688033a2401343ff8cae576a1fec6572bfd0fee413802687f3) (ReplayFast.packedGroup 6 0x76c0cd80010b51024e04a80930d865914100837128e621f42b882032e1a024c361964504020dc4a39887d10fe20543da86d703f60a1c93281db055e001cad081f30b7e56bc1e595f503f1024e1b8809528e621fc3da936503f6080c04996250401024e20a8092812b1924101409390fe21f43da857126ca51e4b6481fa812300dc037808b069e14940f9408b8a4a07ea037c03702260742025c03704260d3c11a4029810a477c19880b7008a00a418182d9171900a68ef8029278202d2014c0452b2e056c9e3808b06860974022959704ae024c0378f79005209840bf8095053e012c3088241059e4f042288090812b1f040ec4093a3be0cc402280a10f6501be045834304c2477c19880b7008a565c12b825d02ae056c00b93b3012a4f1c049822f0aaa025c04c80a300de08c41168dc68147075c6e1829f0481026601b8d6f1a8a10bc0f9409796c63dfc7c38d811b7e3e747cf81ff005e08c43d14095866231aa045d1df066202dc02295970682022c8ef8331008a565c0ad93c101260324197857a81274f1c3ee856e811702841594045a3be0cc405b808b27960d241688347054247b4a078257008a024c12b8171276636ec1898fe51e2e3ab480182770119024e1a482a104e1011615080a10aba158c2b280172766407c7ae907720f63c4c7ff8ddd046204b41f98044811703348ef80b70662021418182d92a5a06a483f80790a921fac83c4087806e04dc1a78214810b0314123800d010a06b41a780b8810715b4a83856e80ff0b6411c404b853e04e2018c4170061002601880250a6a00f400485531b9a375c025808300fe013a041c1410a0e4edc2058430809700942a98535013e4b34059851b05ae0f1c0e280230d3e0a7c12b825d2a4e16f42044009807a019c0128031009614d42b7826906e6020c9e09569013e04ac2c78009038a006c28d82d726da097414f834d0d3e4c242e385bd17b6048c440887d105a21b404383372c4a02dc0ea821f00bd021e2518f28810700c401e856f0106021c1f6834502c5021e01285352a4a00c401e856f236e31a428d8007012d020e01880a880ff024c1aa404384220f3c10240318096009429a80bf00ce0dcc38b887f0ff200c4157817d0556120c324804322ea222c1e1833921de0992021c2ab0c92009429a817d0906104405f83730e2e21fc3fc88810fca128c25384a5008601fc22a8189097901fe0128535055602fc1b9871710fe1ed4440925707860ce4165808304ca08342df838d00fd020e012853502fa4d94b1281ee8087009429a817d09d613bc15580bf06e61c5c441878b0aba156402183c3096a065c0cc81510156112c6fd95251651010e0128535017e0dcc38b88810fca0aac324845d02fa120c20888850eae220c3c5887f0ff220b492b844f08aa12f41cf937f015e010c0bf839480ff0a6c15f404384ca120c17b82f1102a1be4021820f25ca0a6c13383c505d5010e3b0886f0f7215e4194828910a100c6012804b0a6a02fc03383730e2e21fc40a87ab0d6200c450382c72c4a4ce4108817f094e0912018c025009614d405f806706e61c5c43f88150ff222043f28247090613b42e8804321fe0c9419380312c4a0b02018c8152c221fe47ed83eb265613b424184650d621fcc32486d900fe111c04a82cd006101fe15c81f900631174018875d095e1f341d885da80cf009429a8037009602fc1b9871710fa21b49ca84628097012c03383e700ce012c01280758ab2116a033d62502be006c1a6824700ce012c0128535020a01d428d803d27261a64249807f276605e407e952506d203bc03c8071261202cc1f48021140e1064a3089650b2e184c0dd8701194221c4143881516962c8a03fc15f007a01fc07b8e0480ff057c03a851b038a009429a837718d101d60af804b004a14d4211807507f210c404f94cd0ab6071c7024075884618240af81c50036009429a82470ab2157421680a31e3a15eca928e2d06ee165a033c0470469012e02580f7007a019c01283150af60d54173840b0aa614d4283814701da144c0454067804a14d402595470816154c07b803d011a0b5c121829f0782141c0a38ded095641bc03f8fbe809703dc01e80250a6a091c2b7835705d202340258fd107220e2483f90ab273a1ca4b47404b83da14c45d684ed0d8500f60af80250aba155c01e8087009500f601285570aba00f4025c099009d00f60128067080a14d4963804b0aae156c2ae8547009e01ec03a817302ea00f41f0822706ca18d4a53857b010628ac6d740839a5602c4a5d808306321daa058cf6b1c4a18ec7b740839a56020ca5d87670ee6129c7008ebf1d86112c058403d9c5600f40464087a61240d428d404b809600942ad855d034e069416b825e8097012c0b880250a6a057c03385570ab615742a3817300662824361808709da00dc1574087a17a3dcc6fa81bf21b5012e0af804b00cf2ae4925851a809700942ab855d010d009606f80d100ce0084aa78025034a59140af81432596012ca348519070a04742b18565026602dc0db8f4f258e133409d81530a620b0a099c0df02be14643048162824702fc38b411d807e04cc03240df81a2019c010954f004a0284b22815f28d2372a06ccd1d199608da068d64500ce008406c80df023a02cc03a80d10a0e15a208ec0d90bf9037e033802100e2)))) (q (q (ReplayFast.packedGroup 6 0x276003804707720142039c6cd00e50266356846b220902260259367238e0aaa034c6490211013643590f92361012e025804d00d201fc0448055805a0d42025ca07005a0154292804a802300b414884ff09fa03c400880d902ee05c407a87b2812f151c00c4095805a0f62049c06d07a10036006809c8077003401d4051801a0142047c00d12c9023600681448113003415b4081801a0c5a03fc00d061901ee00682f880e700345fb406d801a1512034c00d04e90136006824c80970034111403d801a2fc200dd56d0471006600c9625001a0064026854309160b64016833f003600f4b4b800700d2027c70284c709ae30ec0258381086a04640754069801a00f4a9a8018807b057c00c401b8032057c006801905b200b4b4b82e5003605d4a9a803d08424cfc218404d8032057c8ae800d009a00640af93272d2e0b64044833e809b00640af800d05b201346fc8019067e5a5c03483810282173a034c00d00320b6419f806d061e5a5c0268df9122200b4034851d0c12183403985cf08ee01ec9cc908306ee4cf405b4073801a560cb67807e80db003416c804d1bf200b40368141080e142a036c00d00325a5c16c804d1bf22444016833f0b9e0e0403480db00e64e64024908307da02da034c6990d3e122c453404d801a006416c802d067e020412b804d00d25a5c036851d0d321a7c24580d701133d14871406980d20cfa040c33f182201a696695691f590066034800d0a820b64016808100320a742158dcf0751006600682d90a8202040468df71cf24a740168019084e0a9c2f0876b0ef60224306808f1b963cf40b4816506d60e0c7649323196a420a047c02d0856373c1214089805a0fc2040c00d0a8200b46a993cb2a9e0b5c040808f00320a9c3084019801a0b642a0802d00020b9486f80190112095c02680ec8113003416c8089011b003416c82d302ce04f46e54019801a0b94000854105b200b414f82bd011a0b4c069801900f255fa046c00d05b2437c0008089885e37da034c00d05b2150492c833e80cf001c023400d848e04a40878069005a003404482a506425ac4432875700ce5992044c51f021d01a61238e94807b10fc01e40638d6202fc64083210a4a0b2202ac36b0001012e05b83311f4a152c83f403d9412000201cc0dd02f5002e1b982c9060e002c105402d800e00f4025802d007204dc15d8063040e589402a81f080c70c84acf887f102a1ed41b9870517621accad0806303d10156025802d057600f401c81372b3e21fc3fc8055165607a202ac02d007204dc02582bb064200f4acf887f102a1ed402a820717621accad0806383b658dc2df962d03c50156025802d007a00e409b959f10fa15c499e8151226e079a01cd641005a012c01e8373040e0aec19186b319aa263c2e281e2805b01a402a8273009600f41b986410142023401c828d069a477c8e58915256222143ab8063005a00a417f86f4805b01540508039069a477c48a8293009e00f4388805504e60234092802d0a8a37e2042c42f000101561398055069e01a4273834d0096028404691df051a0eec04281f50526335c0928675005a37e2042c03d06e619040f782ff103901a602a834d04e6012c01e83730c821c448e581a3110222142df88210eae2fa422b80a1011a477c1dd80630ade013c2a085cf0a05018e0ce82ad0732086404482fe80ab028401cc38b0071012e01b8047014200e41ad80fe807b031401e804b06b60f6a01ec04b076e018c02a8457007a15bc0fa856d0526589407d403d80c6012c0428069007902160318085007b000401e852500a10216031804b06b60a4c001802c80d30edc0468273239e08d202ac05500c709fc02596250a3e014202ac055010a04bc02583b706b60a4c001933d006608d40ab806304e62764046828d024a03d401680691741015602a964502a9015602a8085ac82012a02ac0850002012c1db8055012650649be89150a8a15aa049c0e11e79021602584272c4a0552025c007009600dc02380a10071012e06283b7000e08d40258039820200ca015d30705c50006000802b0476031401c812080cf03141a6968506f6117c042403980560004123823a80570004015803902be019c9b68b0480cf00e40af8095038a0db4000802b017628ec0498aad042e019a04ac02b0002024c556803902be2e4c9b68b05017627245898a3a8127589401cc02b000258ca015c0c5048e0482000c00700724db466a815f012621ac87c83730056000438a83610a462dfa01cc007000200dc01c886b21f2025201cc6b7007100ae000852700550256b7c86068057001c015800100ce28b41dc8b828127000435b8001006e00e6644804680570dcc00086b70055000601c81fd26a200e40fe8001049221fc40a96b1055d00e60008a0705f9000600380010d860dcc04a81fb03e60d3c01c86d503860c8c15740398072024c0fe837300021b0c1368cd507de07e40ed8719040500e604981fd00720dcc1578007064607cc199834f1349000604a8001012607f48ef835f03e602840804095812659040fe4001812607f40008039ac8207ea000d64504020abc1b99367110a1d5c441878b10fa15c443f8815110220b436580950962024c0fe83230d665b8463f83f7000e07cc1a796eb0c1600e40d0826d04de33541f6936d07de07e40558151226e) (q (ReplayFast.packedGroup 6 0x1e4a01ac0b7066205cc82b80070089008e00c802d003e004c00682a3016e0cc40138035034e0b5c12b82370102090405e8f4f053e02cc01183be806b38fc00fc00d054602dc1988027003e00d472c40399bfa129c72b4035812e00b4098811f23da03cc1a48175006a41dc8408ddd1aee0fd440783972a6500d604b802d1b723d647af80c3085e0e1c814401f812e00b4009800d054602dc1988027067a001c00f816702ca08cc82b803520ee42046ee8d7707ea203c1cb9028806b025c0168da9004e0a8c72a8e5b1b46382c6fe83f5018610bc09382b108d238d43f69483060238e200fc019227e15a2009c02d002610340168013001a0a8c05b8331004e4f0420f8001101e3772009c2a300264b44151800d002602dc198802d0032033c9e0928d2432096c220801f04f200046c280351af6077c201843b0acd00d64f191ed02f1004e05b8331006a02dc1988e5920ca06540c68f1304663e82006c019005a003414182a3066202dc01c8013000e3b8201cc0190ab615948414013805a0064006827d054602dc19880390ab24b3437a8013067a02d201cc00d007200b400c827d259a06ba01cc019005a00941418021800214c4005400d805a0064010800d0506000413e82a3016e0cc416b803904ae4f04059812b00ee008c21e805e807300640168007050638b409889e314ce05e44738435053e146c01c84d700d9008600c802d001a0a0c13482a3016e0cc401381a50aca15840ef82d7000e078411e829f004234144f1967f1e9d008601382a32a9e0974010805c801b006415180b7066200f42b2855b0026553c006801f23d900f615180b7066200f46bd89e31c7e04c201ec019005a0a8c198855900d2278c0bc806b086a00f2035c2a3066208fc6864069854602dc09a403d873a343201dc02d00120062015c06900d5009e00c82a3005600ec01580270dae1b4c01e826519aa099a01ec02d004e1b4c01585bf000e0dcc023910d10e621ac92b90f926a6471c5e5838d178d009e0138007008e01348864027803200b4015803d2c8a16fc00582ab1562220492b882d000e0aec9a982bf053e0de41be838d03be099c41c81db04c60f1c03884ff251a15bc1ee8255004d00ae2df802b00961ff442c90f906e64d9c025402b803200b419185bf054600dc03d86cb0ffa026442d8859000221b487c8283033e044497380a70bee18348bc827b06da0fec015407b803200f4b2280738a4e014201ec019005a02342df807b001205fc22483e502fa0ebc051804b033e341c438803d102a0e34039407b811a16fc03d804b058619240e6817c80e71ff403996e080f7006401b808d0b7e02a40be832300f603da054c019011a0a8c05481a500da547c086817c815301b4151802d00320f24056408d805a006415184b1015202ac004806d011a02b62b682550ad61f4c941408d803200b425880ab001201b400080a9054606940d3951f01aa420c1ef808d0646434c0568339055502b635c86230a5200dc028806928d902ae05484b10126013e016801905060a9cb2a804f02be4c4c9e081750d321a7c0604093805a024c00c40a9815600b400c82a30002002400586230a5202a2055c019005a0b8405583b3001502ae03f86b9054647cc43e886d2586056402340a9800e014458e853281475be49c587fc813b1ac435f81ee80f71ab4264887910b617dca2f406f8d96002c02c804d0439002e02c806f0016027c105400b80de0004003800b0a4a07c2005c07b00de0004005802d05ae012c1b9834f06461b2c9b381c3110221fc1369257102a0fb43fe80770b7e09042928abb053e077203dc31100df00b41b5800b80960dcc043800700b202dc03d808910fe1eac3da8815013e0a9410582c900de002c36586b30ffa43fc1438bb1056a16fc0ed849b2c5a1b6c1474087805a012c1b98089110a1d5c43f88150f6a0274153828300b2576400380b705ae021c36b8bb126ba076c08380a3033a553c1cc826d004d021e01680b70096099404386cb0ffa070c2df826d0101028e01683f1081e012c1b9808910fa15c443f87b5013a0a0c00380590a8e1b5c9ae80a305760a941a789dd03064af2051c02d00961b5c1438373011221fc3da82f3054e0b5c4428757102a1acc1de834f0456079c32480a8813b00b4141805900960dcc003854703de082c16f82dd042a1b2c8d882d707e221fc43e8885081e0b043da88150ae21d5c324809d0aba028c35880a9805a0b5c15381cf06e6109c05b8331036221e41de85bf07ee0d340148081068602b4a85826d04a211a41cc814b0e261fb2051c02d05060a9c08389e305de1a44345850f077a0544906409d80961b2c8d8887f0f6a0dcc05b8331013a041c4f182ef1d521a2c25381b0813b00b405b804b06621b2c8d888850eae21f42b8887f102a0dcc14182a70d624af41de80f9069a00a202cc05900fb012c04e80a3051e0dcc03e40a3ac82016404e82a50d62012c164933d0642055c0ad8465052a028c75780c680fb00b402c809d054a1ac402581f50e2a21fc40a964105924cf4190899502ae056c97b85bf03ba0b5c1f4807d053e3d6c30840a38096192411240a1882a11ea04ec059013e00b41ad8293013a0d2443e81510ae24af420783f0813f1494000409dac7e022202cc52700a20274b208b2d000e011c35b80591779) (ReplayFast.packedGroup 5 0x45414889a716f601e402c802d0032002422983e50506015c0b78cc32229007e00f962500b1008e07b80218772011a00fc019001a001c04780b703de007cb22837326ce006400686b110fe21f440a886d0992067c2df800b04160254045401f801a07bc05b808f000e174410883b9140500760a3814d15b5006e00c802d00361014002401b803200b414182a7003608da00bc019005a0a9c14195d903ea110421f841b086200fc2098061080a08840ef83dd02f219d444a400f803200b414182a701d90036006834d001d00360168019001a005c013828308b5005e00c801d004a004c0058016803b00b400c800d004e01d400bc02d001a009c1f3400d802e00341bb936d03ca056c00c802d004e0b5c1d28009001a57ec0f5801d2ad2094c11b401d803200b4006891118a601b4041811700c9005e00c802d006200b400c800b002e14a4000836b0019005e023910d10d643e431280510d720034013801727d20dcc0154017ae2a0142009c5310001003e8ef800d803200b404b801f01ca001c009800d054602dc198802705ae005c010800f20c2007400082a7074a073c036855d00b602042bd809b1baa393c26a877720bd0076213842f0046375200bc02d05ae001c00f800d054602dc1988027069a0d1c1a19481066a00a40ab86a1038210341358017299a06d40008d85074210da007c02d00320b5c00f80e5000e004c00682a3016e0cc40138021006a109c15395d9074a02040e795fb00da15ec2ae855500b60d2ca418d35013600740b684d5005e0f54020800f007217840c6876b04121d7a01ac0210002008c00e842f006a39540c9818d1eb205a47ce4035806a3e740c3818b1eb200f478740358032157483c401d806a368c0228dbf02d2007489681911b6101160c3818b1b7236c401ec15b0b2a497a01ac193031a44ac6df4023a76605bc0ba813e804300b41a39481066a414c0ab8017000210bc6e993b3299a103200fc02d001a009c22d802d0032007c0bf82d7004e00841d28037010d0086151817f0121007e016801905ae0034013801f04ae08dc04080310041007e0168019004e0a8c19880b7001a004c00f82d7004600d42ae8175074a014c000403580260a8c05b83311c5a278c45e803922be0a8c19880b7002622f44f181851d01008e7268f550692093c0c282a123da3e5200fc02d05ae0cf4829801f004605ac0b38ea1176a541c83e4023803200b405a8dd3176a10bc2ae83a50001007e01682d704ae4f0404080851ba5004e016800d054602dc19880270026007c0118257085a0cf41f8800700024ecc014810b1ba5008e00f82a3016e0cc4011803522d2))) (q (ReplayFast.packedGroup 4 0xaa41ee401d801a012c1b981ef054a1214b6480a0802b0064006800b0a4a082c02a800d2c82082a007c019005a003c02880bf06e61c5c43f87f9002a002c14a82a5012613b40008063088e0a3c36c8224802b003c02880bf06e61c5c43e886d0d6e4b0c033400f8032149c0058093013d00160138147029a2b6c00680050002003c00e837e800b001c00c802d004e053400f8147004a0b6c007801d0016025400a8004804b0064006800f003a002c04a85bf0096009c27f81ef04220b0474d9610803b006401384ff004a1554027803a801f00b400c8027003a00942a98555006e0694038800900660a9caec8453083a02cc0b7800f01c50076014801d004d00a6039800d0032009c0f784e70d9614c40008029008e01bc2c385bf012900a600c802d0a62000414182a700f2029c708827b07f5009e0168019001a069401381ef005200ac1ee800100621b2c01b804d220900c600c802d0052069401583dd001201ca017c06f00cd00ae006802703de00a401b802b0002441443590f92df201fa015c00d003200b401381ef00520a0c01182a7003e01c403f806f008e029c9fb83d304f607dc07480ca804700640168283262e008a014c019003e00a4503800a80530064006802d004e06941ee800100120dfa013c019003e0694081832d029e) (q (ReplayFast.packedGroup 3 0x174443f80b70ff2111c0218fda800300040098005000601540068005000600040f7808f000e0082002c019001a000402c81ef005e03da001c02d00320a0c0008037001e001401980030016069c0ba93f701cd002e00c802d05060f242b784c709c20b5c1f14003803200b415382832bb205a40b783c90ade110421f84bf083610c49e18160800300340168019001e002c00a8001002e0b0400e82910006004400d80490236077a00ec00d00aa0b0200bc00d003200b4025837300160054000808910fe205400e801700fa085404e958f0b7e0f6200bc015000200b41b54011803200b4001801b0506005c052801101e2) (ReplayFast.packedGroup 1 0x9625005a00640068001001259140f780030046013a001c019005a003400081ef2c8a012c10882c12df2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38345 : (runProg 6 (evenMask 217) (s38345,get4 s38345 0) p38345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h47 h64 h78 h87 h93 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u29 := (R u93 Z1447 93)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have u85 := (R u117 (R u93 (R u87 Z1064 87) 93) 117)
  have good : Claims4 f s38345 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,Z7586,(R u1 Z5 1)⟩,⟨(R u4 Z978 4),Z5076,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),(R Z5815 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),(R Z6900 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3884,(R Z7730 u47 47),(R u1 Z176 1)⟩,⟨Z1224,(R Z5187 u124 124),Z1224,Z1224⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨Z2909,Z7057,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z472 78),(R Z4328 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1376,(R Z5451 u124 124),Z1376,Z1376⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6346 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3180 u64 64),Z7232,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4616,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1608 32),Z5683,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3420,Z7418,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,Z7641,(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),Z5098,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1914 117),Z5831,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z6926,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4158,(R Z7768 u64 64),(R u78 Z263 78)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5355,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u42 Z2145 42),Z6082,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2938 121),Z7118,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4361,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1401 32),Z5479,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u46 Z2350 46),Z6442,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3245,Z7263,Z3245,Z3245⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4646,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u65 Z1689 65),(R Z5699 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6719,Z2613,Z2613⟩,⟨Z3547,(R Z7441 u47 47),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,Z7673,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1117,(R Z5141 u103 103),Z1117,Z1117⟩,⟨Z1973,(R Z5854 u124 124),Z1973,Z1973⟩,⟨(R u53 Z2808 53),Z6965,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4186,(R (R Z7816 u47 47) u64 64),(R u4 Z346 4)⟩,⟨Z1320,(R Z5387 u124 124),Z1320,Z1320⟩,⟨Z2219,Z6170,Z2219,Z2219⟩,⟨(R u121 Z2977 121),(R Z7160 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4500,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u93 Z1485 93),(R Z5496 u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6501,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3314 u96 96),Z7293,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z888,Z4680,Z888,Z888⟩,⟨(R Z1764 u106 106),(R Z5731 u103 103),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,Z6783,Z2667,Z2667⟩,⟨Z3613,Z7469,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3862,Z7699,(R u68 Z160 68)⟩,⟨(R u87 Z1175 87),(R Z5169 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2044,(R Z5870 u124 124),Z2044,Z2044⟩,⟨Z2890,(R Z7000 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u1 Z389 1),Z4293,(R Z7842 u64 64),(R u1 Z389 1)⟩,⟨Z1341,Z5407,Z1341,Z1341⟩,⟨Z2239,Z6262,Z2239,Z2239⟩,⟨(R u121 Z3037 121),Z7189,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4538 u103 103),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1535 93),(R Z5657 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2498,Z6549,Z2498,Z2498⟩,⟨Z3355,(R Z7352 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z938 u23 23),Z4708,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1817 u103 103),Z5792,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2696,(R Z6847 u64 64),Z2696,Z2696⟩,⟨Z3651,Z7512,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R Z7615 u47 47),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),Z5082,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z5819,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),Z6905,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3930 u103 103),Z7736,(R u65 Z206 65)⟩,⟨(R u57 Z1244 57),Z5192,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2100 57),Z6038,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2916 57),Z7076,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4344,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1384,(R Z5457 u103 103),Z1384,Z1384⟩,⟨(R Z2293 u124 124),Z6361,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3206 u125 125),Z7239,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u15 Z710 15),Z4626,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1614 32),Z5687,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2582,Z6646,Z2582,Z2582⟩,⟨Z3463,Z7424,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,Z7645,(R u65 Z33 65)⟩,⟨Z1077,(R Z5127 u103 103),Z1077,Z1077⟩,⟨(R u46 Z1935 46),(R Z5835 u124 124),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2780 117),Z6935,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z277,Z4168,(R Z7788 u47 47),Z277⟩,⟨Z1296,(R Z5360 u124 124),Z1296,Z1296⟩,⟨(R u42 Z2151 42),Z6106,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7125 u47 47),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z551 4),Z4366,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1418,Z5483,Z1418,Z1418⟩,⟨(R u46 Z2356 46),Z6454,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3257,(R Z7271 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4656,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1700 65),Z5704,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z6737,Z2639,Z2639⟩,⟨Z3564,Z7447,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R Z7681 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1124 u85 85),(R Z5147 u103 103),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1981,Z5858,Z1981,Z1981⟩,⟨(R u53 Z2820 53),(R Z6979 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4256,(R Z7822 u64 64),(R u4 Z353 4)⟩,⟨Z1327,Z5391,Z1327,Z1327⟩,⟨Z2224,Z6194,Z2224,Z2224⟩,⟨Z2999,(R (R Z7171 u47 47) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),(R Z4504 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u93 (R Z1498 u85 85) 93) u125 125),(R Z5500 u124 124),(R (R u93 (R Z1498 u85 85) 93) u125 125),(R (R u93 (R Z1498 u85 85) 93) u125 125)⟩,⟨(R u46 Z2465 46),Z6514,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3319,Z7301,Z3319,Z3319⟩⟩,⟨⟨Z899,Z4686,Z899,Z899⟩,⟨Z1773,(R Z5741 u103 103),Z1773,Z1773⟩,⟨Z2674,(R Z6805 u64 64),Z2674,Z2674⟩,⟨Z3619,(R Z7476 u47 47),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,Z7706,(R u68 Z164 68)⟩,⟨(R u87 (R Z1179 u85 85) 87),Z5173,(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨Z2056,Z5962,Z2056,Z2056⟩,⟨Z2897,(R Z7013 u47 47),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z415 65),Z4300,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5412 u124 124),Z1358,Z1358⟩,⟨(R u42 Z2243 42),Z6298,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z3041 121),Z7196,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4548 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1545 78),(R Z5662 u103 103),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2502 u110 110),Z6562,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3373,(R Z7369 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u87 Z944 87),Z4716,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u4 Z1827 4),Z5800,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2705,(R Z6862 u64 64),Z2705,Z2705⟩,⟨Z3689,Z7523,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R Z7624 u47 47),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5086,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),Z5823,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u117 (R Z2752 u85 85) 117) u125 125),Z6911,(R (R u117 (R Z2752 u85 85) 117) u125 125),(R (R u117 (R Z2752 u85 85) 117) u125 125)⟩⟩,⟨⟨(R u65 Z219 65),Z4126,(R Z7745 u47 47),(R u65 Z219 65)⟩,⟨(R u121 Z1265 121),Z5319,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z6054,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),(R Z7081 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4350,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1389,(R Z5462 u103 103),Z1389,Z1389⟩,⟨Z2334,(R Z6390 u47 47),Z2334,Z2334⟩,⟨Z3211,Z7243,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z717 15),Z4632,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1623 32),Z5691,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2601,(R Z6670 u64 64),Z2601,Z2601⟩,⟨Z3491,(R Z7431 u47 47),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3793,Z7650,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,Z5132,Z1090,Z1090⟩,⟨(R u46 Z1942 46),Z5845,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2784 117),(R Z6943 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z304 u23 23),Z4173,Z7801,(R Z304 u23 23)⟩,⟨Z1305,(R Z5366 u103 103),Z1305,Z1305⟩,⟨Z2189,Z6126,Z2189,Z2189⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7132,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4480,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5487,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u46 (R u42 Z2365 42) 46),Z6474,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨(R Z3261 u125 125),(R Z7277 u64 64),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u65 Z840 65),Z4666,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1729 42),(R Z5718 u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2658,Z6753,Z2658,Z2658⟩,⟨Z3572,Z7455,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,Z7689,(R u4 Z145 4)⟩,⟨(R u87 Z1160 87),Z5161,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2001 u47 47),Z5862,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2843 117),Z6984,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4278,(R Z7830 u47 47),(R u68 Z367 68)⟩,⟨Z1331,Z5396,Z1331,Z1331⟩,⟨Z2230,Z6226,Z2230,Z2230⟩,⟨(R u57 Z3003 57),Z7177,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z599,Z4512,Z599,Z599⟩,⟨(R u32 Z1513 32),Z5504,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6530 u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3333,Z7334,Z3333,Z3333⟩⟩,⟨⟨Z911,Z4693,Z911,Z911⟩,⟨Z1787,(R (R Z5747 u103 103) u124 124),Z1787,Z1787⟩,⟨Z2679,(R Z6828 u64 64),Z2679,Z2679⟩,⟨Z3633,(R Z7482 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,Z7712,(R u68 Z168 68)⟩,⟨(R u32 Z1196 32),Z5178,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2073,Z5978,Z2073,Z2073⟩,⟨Z2901,(R Z7024 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z424 65),Z4305,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1366,(R Z5416 u124 124),Z1366,Z1366⟩,⟨Z2248,Z6310,Z2248,Z2248⟩,⟨(R Z3075 u64 64),Z7204,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4596,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1560 32),Z5675,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2507,Z6578,Z2507,Z2507⟩,⟨Z3380,(R Z7389 u47 47),Z3380,Z3380⟩⟩,⟨⟨(R u87 Z954 87),(R Z4722 u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1834 4),Z5806,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2716 u124 124),(R Z6873 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3696,(R Z7551 u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,Z7635,(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z5094,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1891 53),Z5827,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2756 53),Z6917,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z251,Z4142,(R Z7758 u64 64),Z251⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5324 u124 124),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u42 Z2138 42),Z6066,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2933 121),Z7107,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z535,Z4355,Z535,Z535⟩,⟨Z1393,Z5475,Z1393,Z1393⟩,⟨(R (R Z2345 u110 110) u125 125),Z6410,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7254 u47 47),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4638 u124 124),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5695 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2608,(R Z6702 u47 47),Z2608,Z2608⟩,⟨Z3500,Z7436,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3800,(R Z7664 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1113,Z5136,Z1113,Z1113⟩,⟨Z1963,(R Z5850 u124 124),Z1963,Z1963⟩,⟨(R u117 Z2788 117),Z6960,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4180 u124 124),(R Z7807 u64 64),(R u4 Z339 4)⟩,⟨Z1313,(R Z5372 u103 103),Z1313,Z1313⟩,⟨(R Z2212 u47 47),Z6146,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2953 57),(R Z7149 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4492,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5492,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2433,Z6494,Z2433,Z2433⟩,⟨Z3298,(R Z7284 u47 47),Z3298,Z3298⟩⟩,⟨⟨Z864,Z4673,Z864,Z864⟩,⟨(R Z1760 u106 106),(R Z5727 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2662,Z6768,Z2662,Z2662⟩,⟨Z3585,Z7462,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3858,Z7695,(R u4 Z155 4)⟩,⟨(R u87 Z1164 87),Z5165,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2032,(R Z5866 u124 124),Z2032,Z2032⟩,⟨Z2878,(R Z6989 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z377 68),Z4288,Z7835,(R u68 Z377 68)⟩,⟨Z1337,Z5402,Z1337,Z1337⟩,⟨Z2235,Z6250,Z2235,Z2235⟩,⟨(R u57 Z3013 57),(R Z7185 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4530 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u93 Z1531 93),Z5508,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2488,Z6538,Z2488,Z2488⟩,⟨Z3341,Z7347,Z3341,Z3341⟩⟩,⟨⟨Z916,(R Z4698 u124 124),Z916,Z916⟩,⟨(R Z1813 u103 103),(R Z5752 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2684,Z6833,Z2684,Z2684⟩,⟨Z3642,Z7501,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3880,(R Z7722 u64 64),(R u68 Z172 68)⟩,⟨(R Z1205 u23 23),Z5182,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2079 u103 103),Z5994,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2905,(R (R Z7035 u47 47) u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z431 65),Z4310,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,Z5447,Z1372,Z1372⟩,⟨(R u42 Z2258 42),Z6326,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7226 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4608,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u93 Z1592 93),Z5679,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6606,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3413,Z7400,Z3413,Z3413⟩⟩,⟨⟨Z967,(R Z4728 u124 124),Z967,Z967⟩,⟨(R u68 Z1848 68),(R Z5811 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),(R Z6883 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3719,Z7568,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R Z7587 u64 64),(R u1 Z7 1)⟩,⟨(R u4 Z980 4),Z5079,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z5816,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z6901,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3885,(R (R Z7731 u47 47) u64 64),(R u1 Z180 1)⟩,⟨(R Z1234 u96 96),Z5189,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6022,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2910,Z7070,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z478 78),Z4336,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1377,Z5452,Z1377,Z1377⟩,⟨(R Z2290 u106 106),Z6350,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3195,(R Z7235 u47 47),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z706 15),Z4620,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1609 32),(R Z5684 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2560,Z6630,Z2560,Z2560⟩,⟨Z3422,Z7421,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R Z7642 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z5099 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1917 117),(R Z5832 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),(R Z6929 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4159,(R Z7775 u64 64),(R u78 Z268 78)⟩,⟨Z1288,Z5356,Z1288,Z1288⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6090 u47 47),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u121 Z2942 121),Z7119,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4362,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1407 32),Z5480,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u46 Z2351 46),(R Z6446 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3246,(R Z7264 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4648,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u65 Z1692 65),Z5700,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6720,Z2623,Z2623⟩,⟨Z3550,Z7442,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R Z7675 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1118,(R Z5142 u103 103),Z1118,Z1118⟩,⟨(R Z1974 u110 110),Z5855,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2809 53),Z6966,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4187,Z7818,(R u4 Z347 4)⟩,⟨Z1322,Z5388,Z1322,Z1322⟩,⟨Z2220,Z6174,Z2220,Z2220⟩,⟨(R u121 Z2979 121),(R Z7162 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4501 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u93 (R Z1495 u85 85) 93) u125 125),Z5497,(R (R u93 (R Z1495 u85 85) 93) u125 125),(R (R u93 (R Z1495 u85 85) 93) u125 125)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6502,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7296,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z892,(R Z4682 u124 124),Z892,Z892⟩,⟨Z1765,(R (R Z5735 u103 103) u124 124),Z1765,Z1765⟩,⟨Z2668,Z6787,Z2668,Z2668⟩,⟨Z3614,(R Z7471 u47 47),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3863,Z7700,(R u68 Z161 68)⟩,⟨(R u87 (R Z1176 u85 85) 87),Z5170,(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨Z2052,Z5871,Z2052,Z2052⟩,⟨Z2892,Z7003,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z392 1),Z4294,(R (R Z7847 u47 47) u64 64),(R u1 Z392 1)⟩,⟨Z1343,Z5408,Z1343,Z1343⟩,⟨Z2240,Z6274,Z2240,Z2240⟩,⟨(R u121 Z3038 121),Z7191,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u93 Z645 93),(R Z4540 u103 103),(R u93 Z645 93),(R u93 Z645 93)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5659 u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2499,Z6550,Z2499,Z2499⟩,⟨Z3357,(R Z7361 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z940 u23 23),(R Z4710 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1818,(R Z5793 u124 124),Z1818,Z1818⟩,⟨Z2698,(R Z6855 u64 64),Z2698,Z2698⟩,⟨Z3683,Z7514,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R Z7617 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),Z5083,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),(R Z5820 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z6906,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3954,Z7739,(R u65 Z208 65)⟩,⟨(R u57 Z1250 57),Z5315,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2121 121),Z6042,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),Z7077,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4346,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1385,(R Z5458 u103 103),Z1385,Z1385⟩,⟨(R (R Z2294 u106 106) u124 124),Z6362,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3207 u110 110) u125 125),Z7240,(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨(R u15 Z711 15),Z4628,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 Z1617 32),Z5688,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2585,Z6654,Z2585,Z2585⟩,⟨Z3465,Z7425,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,Z7646,(R u65 Z34 65)⟩,⟨Z1081,Z5129,Z1081,Z1081⟩,⟨Z1937,(R Z5836 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2781 117),Z6937,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z281,Z4169,(R Z7790 u64 64),Z281⟩,⟨Z1299,Z5361,Z1299,Z1299⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6110,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z2946,Z7126,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z554 4),Z4367,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1422,Z5484,Z1422,Z1422⟩,⟨(R u46 (R u42 Z2359 42) 46),Z6462,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R Z3258 u125 125),Z7272,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z814 1),Z4660,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5705 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,Z6743,Z2648,Z2648⟩,⟨Z3566,(R Z7450 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3831,(R (R Z7686 u47 47) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1125 u85 85),Z5157,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1984,Z5859,Z1984,Z1984⟩,⟨(R u117 Z2833 117),(R Z6981 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4266,(R Z7824 u47 47),(R u68 Z361 68)⟩,⟨Z1328,Z5393,Z1328,Z1328⟩,⟨Z2225,Z6202,Z2225,Z2225⟩,⟨(R u57 Z3000 57),(R Z7172 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4506,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u93 (R Z1499 u85 85) 93) u125 125),Z5501,(R (R u93 (R Z1499 u85 85) 93) u125 125),(R (R u93 (R Z1499 u85 85) 93) u125 125)⟩,⟨(R u46 Z2467 46),Z6515,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3323,(R Z7304 u47 47),Z3323,Z3323⟩⟩,⟨⟨Z901,Z4688,Z901,Z901⟩,⟨Z1776,(R (R Z5744 u103 103) u124 124),Z1776,Z1776⟩,⟨Z2675,Z6818,Z2675,Z2675⟩,⟨Z3620,(R Z7478 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,Z7707,(R u68 Z165 68)⟩,⟨(R u87 (R Z1181 u85 85) 87),(R Z5175 u124 124),(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨Z2067,Z5966,Z2067,Z2067⟩,⟨Z2898,(R Z7015 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z418 65),(R Z4302 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1362,Z5413,Z1362,Z1362⟩,⟨(R u42 Z2244 42),Z6302,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3072,Z7197,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z683 78),(R Z4552 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1546 78),Z5672,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2503 u110 110),(R Z6565 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3375,(R Z7382 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u87 Z948 87),Z4718,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1828 4),Z5801,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2713 u124 124),(R Z6866 u47 47),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3690,(R Z7528 u47 47),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,(R Z7626 u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5087,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),Z5824,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2753,Z6912,Z2753,Z2753⟩⟩,⟨⟨Z228,Z4128,(R Z7747 u64 64),Z228⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5320,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2128 121),Z6058,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),Z7083,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z517,Z4352,Z517,Z517⟩,⟨Z1390,(R Z5463 u103 103),Z1390,Z1390⟩,⟨Z2336,Z6394,Z2336,Z2336⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7245 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4633,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5692,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2602,(R Z6678 u47 47),Z2602,Z2602⟩,⟨Z3493,(R Z7433 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3794,(R Z7651 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,Z5133,Z1093,Z1093⟩,⟨Z1951,(R Z5847 u124 124),Z1951,Z1951⟩,⟨(R u117 Z2785 117),(R Z6945 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4174,(R Z7802 u64 64),(R (R Z329 u79 79) u103 103)⟩,⟨Z1310,(R Z5367 u103 103),Z1310,Z1310⟩,⟨Z2193,Z6129,Z2193,Z2193⟩,⟨(R u57 Z2950 57),(R Z7134 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4484,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5488,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6486,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R Z3263 u125 125),Z7278,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z845 65),Z4668,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z5723 u103 103),Z1735,Z1735⟩,⟨Z2659,Z6756,Z2659,Z2659⟩,⟨Z3574,(R Z7458 u47 47),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3840,Z7691,(R u4 Z149 4)⟩,⟨(R u87 Z1161 87),(R Z5162 u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2002 u47 47),(R Z5863 u124 124),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6985,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4280,(R (R Z7831 u47 47) u64 64),(R u68 Z371 68)⟩,⟨Z1334,Z5399,Z1334,Z1334⟩,⟨Z2232,(R Z6230 u64 64),Z2232,Z2232⟩,⟨(R u57 Z3010 57),Z7179,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4520 u103 103),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 Z1515 32),Z5505,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2485,(R Z6531 u64 64),Z2485,Z2485⟩,⟨Z3335,(R Z7342 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z913,Z4694,Z913,Z913⟩,⟨Z1789,(R Z5748 u103 103),Z1789,Z1789⟩,⟨Z2680,Z6829,Z2680,Z2680⟩,⟨Z3635,(R (R Z7487 u47 47) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R Z7715 u47 47),(R u68 Z169 68)⟩,⟨(R u32 Z1197 32),Z5179,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2076,Z5982,Z2076,Z2076⟩,⟨Z2902,(R Z7026 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z427 65),Z4306,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,Z5417,Z1367,Z1367⟩,⟨Z2250,Z6314,Z2250,Z2250⟩,⟨Z3076,Z7216,Z3076,Z3076⟩⟩,⟨⟨(R u78 Z690 78),Z4599,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5676,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6582,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,(R Z7391 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u87 Z956 87),(R Z4723 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1836 4),(R Z5808 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2717 u124 124),(R Z6875 u47 47),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3710,(R Z7556 u64 64),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,Z7637,(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z5095,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),Z5828,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),Z6921,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z253 u14 14),Z4144,(R Z7760 u47 47),(R Z253 u14 14)⟩,⟨(R u121 Z1276 121),Z5325,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2140 42),Z6070,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2934 121),Z7108,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4356,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1394,Z5476,Z1394,Z1394⟩,⟨(R (R Z2346 u110 110) u125 125),Z6418,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z3237 u47 47),(R Z7256 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4640 u124 124),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5696,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2609,(R (R Z6706 u47 47) u64 64),Z2609,Z2609⟩,⟨Z3505,Z7437,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,(R Z7666 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,Z5137,Z1114,Z1114⟩,⟨Z1969,(R Z5851 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2789 117),Z6962,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4181,(R Z7809 u47 47),(R u4 Z340 4)⟩,⟨Z1314,Z5382,Z1314,Z1314⟩,⟨(R Z2214 u47 47),Z6150,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7151 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4493,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u93 Z1474 93),Z5493,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2439,Z6495,Z2439,Z2439⟩,⟨Z3304,(R Z7286 u64 64),Z3304,Z3304⟩⟩,⟨⟨Z882,Z4674,Z882,Z882⟩,⟨Z1761,(R Z5728 u103 103),Z1761,Z1761⟩,⟨Z2663,Z6779,Z2663,Z2663⟩,⟨Z3587,(R Z7465 u47 47),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3859,(R Z7696 u64 64),(R u4 Z156 4)⟩,⟨(R u87 Z1165 87),Z5166,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2033,(R Z5867 u124 124),Z2033,Z2033⟩,⟨(R Z2880 u64 64),Z6990,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4289,(R Z7836 u64 64),(R u68 Z378 68)⟩,⟨Z1338,Z5403,Z1338,Z1338⟩,⟨Z2236,Z6253,Z2236,Z2236⟩,⟨(R u57 Z3014 57),Z7186,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u93 (R u78 Z633 78) 93),(R Z4532 u103 103),(R u93 (R u78 Z633 78) 93),(R u93 (R u78 Z633 78) 93)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5654 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2489,Z6541,Z2489,Z2489⟩,⟨Z3351,Z7348,Z3351,Z3351⟩⟩,⟨⟨Z917,(R Z4700 u124 124),Z917,Z917⟩,⟨(R Z1814 u103 103),Z5789,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2689,Z6834,Z2689,Z2689⟩,⟨Z3644,Z7502,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3881,(R Z7724 u47 47),(R u68 Z173 68)⟩,⟨(R u87 Z1212 87),Z5183,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2080 u103 103),Z5998,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2906,(R Z7036 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z436,Z4312,Z436,Z436⟩,⟨Z1373,Z5448,Z1373,Z1373⟩,⟨Z2267,Z6330,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7227,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4609 u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u93 (R u87 Z1594 87) 93),Z5680,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6610,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3415,Z7404,Z3415,Z3415⟩⟩,⟨⟨Z970,Z4730,Z970,Z970⟩,⟨(R u68 Z1851 68),Z5812,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),Z6886,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3721,Z7576,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3732,(R Z7596 u64 64),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),Z5080,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z5817,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z6902,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3886,(R Z7732 u64 64),(R u1 Z186 1)⟩,⟨Z1235,(R Z5190 u124 124),Z1235,Z1235⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6030,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2911,Z7071,Z2911,Z2911⟩⟩,⟨⟨(R Z490 u106 106),Z4338,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1379,Z5453,Z1379,Z1379⟩,⟨(R (R Z2291 u106 106) u124 124),Z6354,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3197,(R Z7237 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z707 15),Z4622,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1611 32),Z5685,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2576,Z6634,Z2576,Z2576⟩,⟨Z3424,(R Z7422 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,Z7643,(R u65 Z31 65)⟩,⟨Z1018,Z5100,Z1018,Z1018⟩,⟨(R Z1919 u103 103),Z5833,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2762 53),(R Z6931 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4160,(R Z7781 u64 64),(R u78 Z269 78)⟩,⟨Z1289,Z5357,Z1289,Z1289⟩,⟨(R u46 (R u42 Z2148 42) 46),Z6094,(R u46 (R u42 Z2148 42) 46),(R u46 (R u42 Z2148 42) 46)⟩,⟨(R u121 Z2943 121),Z7120,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,Z4364,Z546,Z546⟩,⟨(R u32 Z1412 32),Z5481,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u46 (R u42 Z2353 42) 46),Z6450,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨Z3247,Z7266,Z3247,Z3247⟩⟩,⟨⟨(R u78 Z797 78),Z4652,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1694 65),(R Z5702 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6725,Z2634,Z2634⟩,⟨Z3559,(R Z7443 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R Z7677 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1119,(R Z5144 u103 103),Z1119,Z1119⟩,⟨(R Z1975 u110 110),Z5856,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2817 53),(R Z6970 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4188,(R Z7820 u47 47),(R u4 Z351 4)⟩,⟨Z1325,Z5389,Z1325,Z1325⟩,⟨Z2221,Z6189,Z2221,Z2221⟩,⟨(R u121 Z2981 121),(R Z7166 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4502 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5498,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6510,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7298,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z895,(R Z4683 u124 124),Z895,Z895⟩,⟨Z1770,(R Z5736 u103 103),Z1770,Z1770⟩,⟨Z2671,(R Z6792 u64 64),Z2671,Z2671⟩,⟨Z3615,Z7472,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3864,(R Z7702 u47 47),(R u68 Z162 68)⟩,⟨(R u87 (R Z1177 u85 85) 87),Z5171,(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨Z2053,(R Z5872 u124 124),Z2053,Z2053⟩,⟨Z2893,(R Z7006 u47 47),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z395 1),Z4296,(R Z7848 u64 64),(R u1 Z395 1)⟩,⟨Z1346,(R Z5409 u124 124),Z1346,Z1346⟩,⟨Z2241,Z6286,Z2241,Z2241⟩,⟨(R u121 Z3039 121),Z7193,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4542 u103 103) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1543 78),(R (R Z5660 u103 103) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2500,(R Z6557 u47 47),Z2500,Z2500⟩,⟨Z3359,(R Z7367 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z941,(R Z4712 u124 124),Z941,Z941⟩,⟨(R u4 Z1822 4),Z5794,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2699,Z6858,Z2699,Z2699⟩,⟨Z3684,(R Z7521 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R Z7620 u47 47),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),Z5084,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1865,Z5821,Z1865,Z1865⟩,⟨(R u117 Z2744 117),Z6908,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3958,(R Z7740 u64 64),(R u65 Z212 65)⟩,⟨(R u57 Z1251 57),(R Z5316 u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2123 121),Z6046,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),(R Z7079 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4348,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1387,(R Z5460 u103 103),Z1387,Z1387⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨(R (R Z3208 u110 110) u125 125),Z7241,(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨(R u15 Z713 15),Z4629,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 Z1618 32),Z5689,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2598,(R Z6662 u47 47),Z2598,Z2598⟩,⟨Z3488,Z7428,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z7647,Z35⟩,⟨Z1087,Z5130,Z1087,Z1087⟩,⟨(R u46 Z1938 46),Z5837,(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R u117 Z2782 117),Z6939,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4170,(R (R Z7795 u47 47) u64 64),(R u15 Z290 15)⟩,⟨Z1300,Z5362,Z1300,Z1300⟩,⟨(R u46 (R u42 Z2155 42) 46),Z6114,(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,⟨(R u57 Z2947 57),(R Z7127 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4368,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1423,(R Z5485 u124 124),Z1423,Z1423⟩,⟨(R u46 (R u42 Z2360 42) 46),Z6466,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R Z3259 u125 125),Z7273,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4662 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R Z5706 u124 124),Z1706,Z1706⟩,⟨Z2649,(R Z6745 u47 47),Z2649,Z2649⟩,⟨Z3568,Z7451,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3833,(R Z7687 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1126 u85 85),Z5158,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1987,(R Z5860 u124 124),Z1987,Z1987⟩,⟨(R u117 Z2834 117),Z6982,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4268,Z7825,(R u68 Z365 68)⟩,⟨Z1329,(R Z5394 u124 124),Z1329,Z1329⟩,⟨Z2226,Z6210,Z2226,Z2226⟩,⟨(R u57 Z3001 57),Z7173,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4508,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,Z5502,Z1500,Z1500⟩,⟨(R u46 Z2469 46),Z6526,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3325,(R Z7306 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z903,Z4690,Z903,Z903⟩,⟨Z1777,(R Z5745 u103 103),Z1777,Z1777⟩,⟨Z2677,Z6819,Z2677,Z2677⟩,⟨Z3629,(R Z7480 u47 47),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R Z7709 u47 47),(R u68 Z166 68)⟩,⟨Z1182,Z5176,Z1182,Z1182⟩,⟨Z2070,Z5970,Z2070,Z2070⟩,⟨Z2899,(R Z7019 u47 47),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z421 65),(R Z4303 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,Z5414,Z1363,Z1363⟩,⟨(R u42 Z2245 42),Z6306,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3073 u64 64),(R Z7199 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4592,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1553,Z5673,Z1553,Z1553⟩,⟨(R Z2504 u110 110),(R Z6566 u64 64),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3376,(R Z7385 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u87 Z950 87),Z4720,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1831 4),Z5803,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2714 u124 124),(R Z6868 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3691,(R Z7530 u64 64),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7633,(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),Z5090,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),(R Z5825 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),(R Z6914 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4130,(R Z7751 u47 47),(R Z249 u14 14)⟩,⟨(R u121 Z1270 121),Z5321,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u106 106),Z6061,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2930 121),Z7085,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z522,Z4353,Z522,Z522⟩,⟨Z1391,Z5473,Z1391,Z1391⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6398 u64 64),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R Z3233 u64 64),Z7246,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4634,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5693,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2606,Z6682,Z2606,Z2606⟩,⟨Z3495,Z7434,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3797,Z7655,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1097,Z5134,Z1097,Z1097⟩,⟨Z1954,Z5848,Z1954,Z1954⟩,⟨(R u117 Z2786 117),Z6948,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z334,Z4176,Z7803,Z334⟩,⟨Z1311,(R (R Z5370 u103 103) u124 124),Z1311,Z1311⟩,⟨Z2198,Z6130,Z2198,Z2198⟩,⟨(R u57 Z2951 57),(R Z7136 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4488,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1444 u124 124),Z5490,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2428,(R Z6490 u64 64),Z2428,Z2428⟩,⟨Z3292,(R Z7280 u47 47),Z3292,Z3292⟩⟩,⟨⟨(R u65 Z851 65),Z4670,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R Z5724 u103 103),Z1744,Z1744⟩,⟨Z2660,(R Z6761 u47 47),Z2660,Z2660⟩,⟨Z3575,(R Z7460 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3841,Z7692,(R u4 Z152 4)⟩,⟨(R u87 Z1162 87),Z5163,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2003 u47 47),Z5864,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6986,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4282,(R Z7832 u64 64),(R u68 Z372 68)⟩,⟨Z1335,(R Z5400 u124 124),Z1335,Z1335⟩,⟨Z2233,Z6234,Z2233,Z2233⟩,⟨(R u57 Z3011 57),Z7181,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4524 u103 103),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1518,(R Z5506 u124 124),Z1518,Z1518⟩,⟨Z2486,Z6533,Z2486,Z2486⟩,⟨Z3337,Z7343,Z3337,Z3337⟩⟩,⟨⟨Z914,Z4696,Z914,Z914⟩,⟨Z1790,(R Z5749 u103 103),Z1790,Z1790⟩,⟨Z2681,Z6830,Z2681,Z2681⟩,⟨Z3639,(R Z7488 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,(R Z7717 u64 64),(R u68 Z170 68)⟩,⟨Z1198,(R Z5180 u124 124),Z1198,Z1198⟩,⟨(R Z2077 u103 103),Z5986,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2903,(R Z7028 u47 47),Z2903,Z2903⟩⟩,⟨⟨(R u65 Z428 65),Z4307,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,Z5445,Z1368,Z1368⟩,⟨Z2252,Z6318,Z2252,Z2252⟩,⟨(R Z3078 u64 64),Z7220,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4600,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u15 Z1572 15),(R Z5677 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6594,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3384,(R (R Z7396 u47 47) u64 64),Z3384,Z3384⟩⟩,⟨⟨Z958,(R Z4724 u124 124),Z958,Z958⟩,⟨(R u4 Z1837 4),Z5809,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2718 u124 124),(R Z6877 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3716,(R Z7566 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3775,Z7638,(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),Z5096,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1905 117),(R Z5829 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),Z6923,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4148 u103 103),(R Z7762 u64 64),(R Z254 u14 14)⟩,⟨(R u121 Z1277 121),Z5326,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6074,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u121 Z2936 121),Z7109,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4358 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1395 32),Z5477,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2347 u125 125),Z6422,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3243,Z7259,Z3243,Z3243⟩⟩,⟨⟨Z758,Z4642,Z758,Z758⟩,⟨(R u1 Z1663 1),Z5697,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z6710 u64 64),Z2610,Z2610⟩,⟨Z3506,Z7438,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3806,(R Z7670 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1115,(R Z5139 u103 103),Z1115,Z1115⟩,⟨(R Z1971 u110 110),Z5852,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2806,Z6963,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),Z4182,(R Z7811 u64 64),(R u4 Z341 4)⟩,⟨Z1316,Z5383,Z1316,Z1316⟩,⟨(R Z2215 u47 47),Z6162,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2955 57),(R Z7155 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4496,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u93 Z1476 93),Z5494,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6497,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7291 u47 47) u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z885,Z4676,Z885,Z885⟩,⟨(R Z1762 u106 106),(R (R Z5729 u103 103) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,Z6781,Z2665,Z2665⟩,⟨Z3601,Z7466,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3860,Z7697,(R u4 Z157 4)⟩,⟨(R u87 Z1172 87),Z5167,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2034,Z5868,Z2034,Z2034⟩,⟨(R Z2881 u64 64),(R Z6991 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4290,(R Z7840 u47 47),(R u68 Z379 68)⟩,⟨Z1339,Z5404,Z1339,Z1339⟩,⟨Z2237,Z6254,Z2237,Z2237⟩,⟨(R u57 Z3015 57),(R Z7187 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4534 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u93 Z1533 93),(R Z5655 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2490,Z6545,Z2490,Z2490⟩,⟨Z3352,(R Z7350 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z926,Z4701,Z926,Z926⟩,⟨Z1815,Z5790,Z1815,Z1815⟩,⟨Z2690,(R Z6836 u47 47),Z2690,Z2690⟩,⟨Z3647,Z7504,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3882,Z7725,(R u68 Z174 68)⟩,⟨(R u87 Z1215 87),Z5185,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2081 u103 103),Z6002,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2907,Z7047,Z2907,Z2907⟩⟩,⟨⟨Z440,Z4322,Z440,Z440⟩,⟨Z1374,Z5449,Z1374,Z1374⟩,⟨Z2273,(R Z6338 u47 47),Z2273,Z2273⟩,⟨Z3158,Z7228,Z3158,Z3158⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4612 u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u87 Z1597 87),Z5681,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6618 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3417,Z7409,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z973 4),Z4732,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z5813,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z6890,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3722,(R Z7577 u64 64),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R Z7604 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),Z5081,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z5818,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),Z6904,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3914,Z7735,(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),(R Z5191 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6034,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),Z7075,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,Z4340,Z493,Z493⟩,⟨Z1381,(R Z5456 u103 103),Z1381,Z1381⟩,⟨(R (R Z2292 u106 106) u124 124),Z6358,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3205 u110 110) u125 125),Z7238,(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨(R u15 Z708 15),Z4624,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 Z1612 32),Z5686,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2581,(R Z6642 u47 47),Z2581,Z2581⟩,⟨Z3427,Z7423,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z7644,(R u65 Z32 65)⟩,⟨Z1076,Z5101,Z1076,Z1076⟩,⟨Z1924,Z5834,Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z6934,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4166,(R Z7786 u64 64),(R u78 Z274 78)⟩,⟨Z1290,Z5359,Z1290,Z1290⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z6098 u64 64),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u121 Z2944 121),Z7123,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4365,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1413 32),Z5482,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u46 (R u42 Z2354 42) 46),Z6453,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨Z3256,(R Z7269 u47 47),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z799 78),Z4653,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1698 65),Z5703,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R Z6730 u64 64),Z2635,Z2635⟩,⟨Z3563,Z7444,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R Z7679 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1123 u85 85),(R Z5146 u103 103),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R Z1976 u110 110),(R Z5857 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2818 53),Z6972,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4254,Z7821,(R u4 Z352 4)⟩,⟨Z1326,Z5390,Z1326,Z1326⟩,⟨Z2222,Z6193,Z2222,Z2222⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7170 u47 47),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4503 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u93 (R Z1497 u85 85) 93) u125 125),Z5499,(R (R u93 (R Z1497 u85 85) 93) u125 125),(R (R u93 (R Z1497 u85 85) 93) u125 125)⟩,⟨Z2454,Z6513,Z2454,Z2454⟩,⟨Z3317,Z7300,Z3317,Z3317⟩⟩,⟨⟨Z897,(R Z4684 u124 124),Z897,Z897⟩,⟨Z1771,(R (R Z5740 u103 103) u124 124),Z1771,Z1771⟩,⟨Z2672,Z6795,Z2672,Z2672⟩,⟨Z3616,(R Z7473 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,(R Z7704 u64 64),(R u68 Z163 68)⟩,⟨(R u87 (R Z1178 u85 85) 87),Z5172,(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨Z2055,Z5954,Z2055,Z2055⟩,⟨Z2895,(R Z7008 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z398 1),Z4298,(R (R Z7852 u47 47) u64 64),(R u1 Z398 1)⟩,⟨Z1349,Z5410,Z1349,Z1349⟩,⟨Z2242,Z6294,Z2242,Z2242⟩,⟨(R u121 Z3040 121),Z7195,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4544 u103 103) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1544,(R Z5661 u103 103),Z1544,Z1544⟩,⟨(R Z2501 u110 110),Z6561,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3372,Z7368,Z3372,Z3372⟩⟩,⟨⟨(R Z942 u23 23),Z4714,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1825 4),Z5798,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2704,(R Z6860 u47 47),Z2704,Z2704⟩,⟨Z3686,Z7522,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R Z7622 u64 64),(R u1 Z17 1)⟩,⟨(R u4 Z990 4),(R Z5085 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,Z5822,Z1871,Z1871⟩,⟨(R u117 Z2747 117),Z6910,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3966,Z7743,(R u65 Z214 65)⟩,⟨(R Z1256 u29 29),Z5318,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u121 Z2125 121),Z6050,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z7080,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4349,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1388,(R (R Z5461 u103 103) u124 124),Z1388,Z1388⟩,⟨(R Z2321 u47 47),Z6382,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3209 u110 110) u125 125),Z7242,(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩,⟨⟨(R u15 Z716 15),Z4630,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1620 32),(R Z5690 u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2600,Z6666,Z2600,Z2600⟩,⟨Z3489,Z7429,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3791,(R Z7649 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,Z5131,Z1088,Z1088⟩,⟨(R u46 Z1939 46),(R Z5840 u124 124),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2783 117),Z6940,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z296 15),Z4172,(R Z7800 u47 47),(R u15 Z296 15)⟩,⟨Z1302,(R Z5365 u103 103),Z1302,Z1302⟩,⟨(R u42 Z2160 42),Z6122,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2948 57),Z7129,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4472 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1441 u96 96),Z5486,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2362 46),Z6470,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3260 u125 125),(R Z7275 u47 47),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4664 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,Z5707,Z1712,Z1712⟩,⟨Z2657,(R Z6747 u64 64),Z2657,Z2657⟩,⟨Z3570,(R Z7452 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3835,Z7688,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1127 u85 85),Z5159,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R Z1998 u47 47),(R Z5861 u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6983,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4272 u103 103),(R Z7826 u64 64),(R u68 Z366 68)⟩,⟨Z1330,Z5395,Z1330,Z1330⟩,⟨Z2228,Z6214,Z2228,Z2228⟩,⟨(R u57 Z3002 57),Z7176,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z595,Z4510,Z595,Z595⟩,⟨(R u32 Z1511 32),(R Z5503 u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2472,(R Z6529 u64 64),Z2472,Z2472⟩,⟨Z3331,Z7333,Z3331,Z3331⟩⟩,⟨⟨Z908,Z4692,Z908,Z908⟩,⟨Z1782,(R Z5746 u103 103),Z1782,Z1782⟩,⟨Z2678,Z6823,Z2678,Z2678⟩,⟨Z3632,Z7481,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R Z7711 u64 64),(R u68 Z167 68)⟩,⟨(R u32 Z1193 32),Z5177,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2071,Z5974,Z2071,Z2071⟩,⟨Z2900,(R Z7021 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z422 65),(R Z4304 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,(R Z5415 u124 124),Z1364,Z1364⟩,⟨(R u42 Z2246 42),Z6309,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3074 u64 64),(R Z7201 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4594,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5674,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R Z2506 u110 110),Z6570,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3378,(R Z7387 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z952,(R Z4721 u124 124),Z952,Z952⟩,⟨(R u4 Z1833 4),Z5805,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2715,(R Z6871 u47 47),Z2715,Z2715⟩,⟨Z3692,(R Z7538 u64 64),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,Z7634,(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z5093,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1888 53),Z5826,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2755 53),(R Z6916 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4132,(R Z7753 u64 64),(R Z250 u14 14)⟩,⟨(R u121 Z1271 121),Z5323,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6062,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u121 Z2932 121),(R Z7106 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z529,Z4354,Z529,Z529⟩,⟨Z1392,Z5474,Z1392,Z1392⟩,⟨(R (R Z2344 u110 110) u125 125),Z6409,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7247 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4636,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5694,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2607,(R Z6686 u64 64),Z2607,Z2607⟩,⟨Z3498,Z7435,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3799,(R Z7659 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1102,(R Z5135 u124 124),Z1102,Z1102⟩,⟨Z1957,Z5849,Z1957,Z1957⟩,⟨(R u117 Z2787 117),(R Z6958 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4178 u124 124),(R Z7805 u47 47),(R u4 Z335 4)⟩,⟨Z1312,(R Z5371 u103 103),Z1312,Z1312⟩,⟨(R Z2210 u47 47),Z6138,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7144 u64 64),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4490,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5491 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2430,Z6493,Z2430,Z2430⟩,⟨Z3293,(R Z7282 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R Z859 u85 85),Z4672,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1750,(R Z5726 u103 103),Z1750,Z1750⟩,⟨Z2661,(R Z6763 u64 64),Z2661,Z2661⟩,⟨Z3581,Z7461,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R Z7694 u47 47),(R u4 Z154 4)⟩,⟨(R u87 Z1163 87),Z5164,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2030,Z5865,Z2030,Z2030⟩,⟨Z2859,Z6987,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z373 68),Z4284,(R Z7834 u47 47),(R u68 Z373 68)⟩,⟨Z1336,Z5401,Z1336,Z1336⟩,⟨Z2234,Z6238,Z2234,Z2234⟩,⟨(R u57 Z3012 57),Z7182,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4528 u103 103),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R Z1525 u14 14) u29 29),(R Z5507 u124 124),(R (R Z1525 u14 14) u29 29),(R (R Z1525 u14 14) u29 29)⟩,⟨Z2487,Z6537,Z2487,Z2487⟩,⟨Z3339,Z7344,Z3339,Z3339⟩⟩,⟨⟨Z915,(R Z4697 u124 124),Z915,Z915⟩,⟨Z1805,(R (R Z5750 u103 103) u124 124),Z1805,Z1805⟩,⟨Z2683,Z6831,Z2683,Z2683⟩,⟨Z3641,(R Z7500 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3879,(R Z7720 u47 47),(R u68 Z171 68)⟩,⟨(R u32 Z1202 32),Z5181,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2078 u103 103),Z5989,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2904,(R Z7030 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z430 65),Z4308,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,Z5446,Z1370,Z1370⟩,⟨(R u42 Z2254 42),Z6322,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7221,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4604,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u93 (R u87 Z1590 87) 93),Z5678,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6602,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3412,(R Z7397 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u87 Z961 87),(R Z4726 u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1838 4),Z5810,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),(R (R Z6882 u47 47) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3718,Z7567,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3776,(R Z7640 u47 47),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z5097,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),Z5830,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z6925,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4156,(R (R Z7767 u47 47) u64 64),(R u78 Z262 78)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5354,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6078,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u121 Z2937 121),(R Z7117 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z543,(R Z4360 u124 124),Z543,Z543⟩,⟨Z1398,(R Z5478 u124 124),Z1398,Z1398⟩,⟨(R u46 (R u42 Z2349 42) 46),Z6430,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨Z3244,(R Z7262 u47 47),Z3244,Z3244⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4644,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1680,Z5698,Z1680,Z1680⟩,⟨Z2611,Z6716,Z2611,Z2611⟩,⟨Z3531,Z7439,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7672 u64 64),Z88⟩,⟨Z1116,(R Z5140 u103 103),Z1116,Z1116⟩,⟨(R Z1972 u110 110),Z5853,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2807 53),Z6964,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4184,(R Z7815 u47 47),(R u4 Z345 4)⟩,⟨Z1317,Z5386,Z1317,Z1317⟩,⟨Z2216,(R Z6166 u64 64),Z2216,Z2216⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7157 u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4498,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u93 Z1479 93),Z5495,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2450 u79 79),Z6498,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7292 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z887,Z4678,Z887,Z887⟩,⟨(R Z1763 u106 106),(R Z5730 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,Z6782,Z2666,Z2666⟩,⟨Z3602,(R Z7467 u64 64),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3861,Z7698,(R u4 Z158 4)⟩,⟨(R u87 Z1173 87),Z5168,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2038,(R Z5869 u124 124),Z2038,Z2038⟩,⟨(R Z2883 u64 64),(R Z6998 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z387,Z4291,(R (R Z7841 u47 47) u64 64),Z387⟩,⟨Z1340,(R Z5405 u124 124),Z1340,Z1340⟩,⟨Z2238,Z6258,Z2238,Z2238⟩,⟨(R u121 Z3036 121),Z7188,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z4536 u103 103),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5656 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2497,Z6546,Z2497,Z2497⟩,⟨Z3353,Z7351,Z3353,Z3353⟩⟩,⟨⟨Z932,Z4704,Z932,Z932⟩,⟨(R Z1816 u103 103),Z5791,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2693,(R Z6838 u64 64),Z2693,Z2693⟩,⟨Z3649,(R Z7511 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z175,Z3883,(R Z7726 u64 64),Z175⟩,⟨(R u87 Z1218 87),Z5186,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2082,Z6006,Z2082,Z2082⟩,⟨Z2908,(R Z7052 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z461 u14 14),Z4324,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1375,Z5450,Z1375,Z1375⟩,⟨Z2275,Z6342,Z2275,Z2275⟩,⟨(R u46 Z3178 46),Z7229,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4614,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1607 32),Z5682,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6622,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3418,Z7412,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z976 4),Z5073,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z5814 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),(R Z6898 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3725,(R Z7585 u47 47),Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38345 ok38345)
