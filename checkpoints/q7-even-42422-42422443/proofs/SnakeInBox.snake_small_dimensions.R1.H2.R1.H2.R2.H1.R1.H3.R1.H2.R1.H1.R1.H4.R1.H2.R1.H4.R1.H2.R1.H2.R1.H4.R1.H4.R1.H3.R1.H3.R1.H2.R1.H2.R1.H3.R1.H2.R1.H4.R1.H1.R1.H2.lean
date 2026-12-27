import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s35519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 15637815465) (lf 117653515976756) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 1022420480512458788) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107210014896) (lf 6493974574551758274586) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1155211) (lf 139647037456436) (lf 1155211) (lf 1155211)) (node (lf 11216124826914795094032) (lf 131948912164918) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 140752723623998) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 122059750637600) (lf 2072701) (lf 2072701))) (node (node (lf 12550660251) (lf 1144046255808168048) (lf 12550660251) (lf 12550660251)) (node (lf 1548475) (lf 8412679180088710447180) (lf 1548475) (lf 1548475)) (node (lf 57731139018789) (lf 8560117989505461846028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195163) (lf 8560181059691454447664) (lf 3195163) (lf 3195163))) (node (node (lf 8191210140627843072142) (lf 9298185920734395400222) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15369543875) (lf 1022408384273760268) (lf 15369543875) (lf 15369543875)) (node (lf 1958091) (lf 122059750490126) (lf 1958091) (lf 1958091)) (node (lf 3391821) (lf 1153042463637340222) (lf 3391821) (lf 3391821)))) (node (node (node (lf 303109) (lf 86864908500997) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 112155421147188) (lf 12550758563) (lf 12550758563)) (node (lf 131955422724240) (lf 1044959919260631078) (lf 131955422724240) (lf 131955422724240)) (node (lf 2056439) (lf 999903581216161818) (lf 2056439) (lf 2056439))) (node (node (lf 6420178585566483398790) (lf 1035930177937129530) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538930286629) (lf 1135032458745249846) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610379350219) (lf 124809335406684) (lf 122610379350219) (lf 122610379350219)) (node (lf 1720444884832075838) (lf 990906278237405220) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14832607387) (lf 837756396002246686) (lf 14832607387) (lf 14832607387)) (node (lf 69823216705591) (lf 9372081008709192351820) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805189808295) (lf 6936651389728249266190) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309863) (lf 936853188446240824) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 837765192095285294) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1022408384407977998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980517101) (lf 6789122477532624715798) (lf 16980517101) (lf 16980517101)) (node (lf 3342681) (lf 140751985573976) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598033) (lf 1080950781048127518) (lf 598033) (lf 598033)) (node (lf 1062952877964951692) (lf 1026940568519524404) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1728709) (lf 1022420481854636088) (lf 1728709) (lf 1728709)) (node (lf 7986798679) (lf 7010555469509138186272) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 1144026464598868044) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 963872580610670650) (lf 1515577) (lf 1515577)) (node (lf 1810651) (lf 140752723869788) (lf 1810651) (lf 1810651)) (node (lf 17249050865) (lf 8117423167627042734118) (lf 17249050865) (lf 17249050865))) (node (node (lf 34636831121431) (lf 1035914782559354910) (lf 34636831121431) (lf 34636831121431)) (node (lf 139650795946142) (lf 8486529212276024311894) (lf 139650795946142) (lf 139650795946142)) (node (lf 15638257893) (lf 6936696425724523053070) (lf 15638257893) (lf 15638257893)) (node (lf 3408183) (lf 1044957171689521208) (lf 3408183) (lf 3408183))) (node (node (lf 88858040197222780681601030) (lf 9371783754641110941742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 1022418280549646358) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 999890386807996438) (lf 7449927727) (lf 7449927727)) (lf 3424613))) (node (node (node (lf 1812062219) (lf 1080959577141149742) (lf 1812062219) (lf 1812062219)) (node (lf 131404458762415) (lf 1026922976333217846) (lf 131404458762415) (lf 131404458762415)) (node (lf 122610110881943) (lf 114361826566204) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248755897) (lf 936852087323983904) (lf 17248755897) (lf 17248755897))) (node (node (lf 10604437638) (lf 1026940570868416602) (lf 10604437638) (lf 10604437638)) (node (lf 94905178115550791936065562) (lf 8486529196882861523002) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241853473) (lf 7231844329804901122060) (lf 6241853473) (lf 6241853473)) (node (lf 3178765) (lf 8560118009296671146032) (lf 3178765) (lf 3178765))) (node (node (lf 105014166282383) (lf 8855355976573503766558) (lf 105014166282383) (lf 105014166282383)) (node (lf 1597507) (lf 9372081016405773746266) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 999900281875922958) (lf 893003) (lf 893003)) (node (lf 3440961) (lf 999917877149237308) (lf 3440961) (lf 3440961))) (node (node (lf 3825541159) (lf 9298122879135705120814) (lf 3825541159) (lf 3825541159)) (node (lf 51132458688525) (lf 1022420480244023328) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657386792527921200) (lf 1153024868766679062) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 3959808043) (lf 131948911968308) (lf 3959808043) (lf 3959808043)) (node (lf 43435743043599) (lf 1044959919126413348) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818463007429755056) (lf 999887088541499418) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13758505101) (lf 119855827861558) (lf 13758505101) (lf 13758505101)) (node (lf 132503030849705) (lf 1026938369496236086) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564384969) (lf 1022435875822960708) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675216444) (lf 999920074293477408) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698373275) (lf 783713200071098398) (lf 14698373275) (lf 14698373275)) (node (lf 4228341815) (lf 8412697194487219961932) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076771388835266596) (lf 1153025967607234572) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473695) (lf 1044949474571255856) (lf 3473695) (lf 3473695))) (node (node (lf 2214846481) (lf 9298239963929923944478) (lf 2214846481) (lf 2214846481)) (node (lf 15369609413) (lf 1022421578413490188) (lf 15369609413) (lf 15369609413)) (node (lf 2056395) (lf 1153042460416114702) (lf 2056395) (lf 2056395)) (node (lf 3408207) (lf 140751448604740) (lf 3408207) (lf 3408207)))) (node (node (node (lf 188423) (lf 86870478733342) (lf 188423) (lf 188423)) (node (lf 12684976293) (lf 1035940071326974004) (lf 12684976293) (lf 12684976293)) (node (lf 5839151123) (lf 846773493613166640) (lf 5839151123) (lf 5839151123)) (node (lf 2056419) (lf 140751448260634) (lf 2056419) (lf 2056419))) (node (node (lf 783713206178758790) (lf 1135009369739460666) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 1144040757645852726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675210) (lf 127558584238184) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358887647) (lf 999895885439959078) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12684894349) (lf 981871586225586206) (lf 12684894349) (lf 12684894349)) (node (lf 34638307647519) (lf 1080983764853276750) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076843046387410583718) (lf 936831195394785294) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440943) (lf 7305793459875714990136) (lf 3440943) (lf 3440943))) (node (node (lf 1351717) (lf 1026916379263418414) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1022420479036063758) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 7305631311597431685142) (lf 15906676941) (lf 15906676941)) (node (lf 3473755) (lf 17181688016) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1187975) (lf 1144001175831429150) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 1144034160575987764) (lf 26941189316623) (lf 26941189316623)) (node (lf 1810629) (lf 1022435875017654328) (lf 1810629) (lf 1810629)) (node (lf 2023655) (lf 999895885037305888) (lf 2023655) (lf 2023655))) (node (node (lf 14027071633) (lf 126452897726542) (lf 14027071633) (lf 14027071633)) (node (lf 3825639449) (lf 1135009369000886330) (lf 3825639449) (lf 3825639449)) (node (lf 1810637) (lf 17181925598) (lf 1810637) (lf 1810637)) (node (lf 3260675) (lf 122059750686758) (lf 3260675) (lf 3260675))) (node (node (lf 34636696870927) (lf 7527109338470707314718) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228358177) (lf 9298194958719975735382) (lf 4228358177) (lf 4228358177)) (node (lf 15638257865) (lf 8117288046444081840142) (lf 15638257865) (lf 15638257865)) (node (lf 3522871) (lf 8117423179721670639676) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120685952352403462) (lf 8412634127599762243630) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638143177) (lf 1022425977131155478) (lf 15638143177) (lf 15638143177)) (node (lf 16175194343) (lf 7231916392896497319958) (lf 16175194343) (lf 16175194343)) (lf 3457383))) (node (node (node (lf 13624254603) (lf 9060139060) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 1144016568389681206) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976631447) (lf 122058407960636) (lf 122609976631447) (lf 122609976631447)) (node (lf 140753998905528) (lf 936853186835628064) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 3825410071) (lf 1135026961187028999) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 8855473085556978401338) (lf 105016045559963) (lf 105016045559963)) (node (lf 23623041056) (lf 936838891842076684) (lf 23623041056) (lf 23623041056)) (node (lf 3326221) (lf 936852088397725744) (lf 3326221) (lf 3326221))) (node (node (lf 122606218076311) (lf 981871586225799198) (lf 122606218076311) (lf 122606218076311)) (node (lf 13624713411) (lf 9298240002412830916708) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 936852086116024334) (lf 909355) (lf 909355)) (node (lf 3178821) (lf 140752388063292) (lf 3178821) (lf 3178821))) (node (node (lf 7046766629) (lf 9298140893534214635566) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 1022425977802244128) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419363537) (lf 1153025968278323222) (lf 141303419363537) (lf 141303419363537)) (lf 3539313)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 10994520702000933650442) (lf 102259816349748) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1504262753983479822) (lf 846767996055027750) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 958515) (lf 7231916395095520575514) (lf 958515) (lf 958515))) (node (node (lf 43432789794827) (lf 139647037456438) (lf 43432789794827) (lf 43432789794827)) (node (lf 1080961229026295952) (lf 1144031961552699446) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1794139) (lf 124808530018374) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910172) (lf 8560081973902582349860) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319067) (lf 783713201815928862) (lf 1319067) (lf 1319067)) (node (lf 4228309039) (lf 9371927886321861476428) (lf 4228309039) (lf 4228309039)) (node (lf 1044961022799544484) (lf 122059750473740) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195173) (lf 1153042462697816112) (lf 3195173) (lf 3195173))) (node (node (lf 10805829777) (lf 918829986595897390) (lf 10805829777) (lf 10805829777)) (node (lf 56630687899719) (lf 1022435872064864268) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 7010456384819777716246) (lf 1941613) (lf 1941613)) (node (lf 3539279) (lf 140751448621126) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1237127) (lf 918821194462494750) (lf 1237127) (lf 1237127)) (node (lf 15906349233) (lf 119852807864372) (lf 15906349233) (lf 15906349233)) (node (lf 1794259) (lf 1022425978875985968) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 8560027928508030550048) (lf 1728691) (lf 1728691))) (node (node (lf 3288473615) (lf 963882476215304199) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930791) (lf 918836583800078394) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 17181925584) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140203773386943) (lf 936849888703348774) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1810573) (lf 1134993975837884446) (lf 1810573) (lf 1810573)) (node (lf 105015911243935) (lf 1144039658134208590) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273498665) (lf 5903651735997144842254) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244337) (lf 999907981276004408) (lf 3244337) (lf 3244337))) (node (node (lf 11342749859) (lf 7527109347266800336942) (lf 11342749859) (lf 11342749859)) (node (lf 5973286981) (lf 1022435872199081998) (lf 5973286981) (lf 5973286981)) (node (lf 1941709) (lf 8560009908611962896406) (lf 1941709) (lf 1941709)) (node (lf 3375457) (lf 140752388325468) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646737) (lf 918829990555516974) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 1135033558256894004) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106587159) (lf 140752723574840) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 7010591498306157215776) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 981902375571374166) (lf 1237015) (lf 1237015)) (node (lf 34638710399019) (lf 8855401027962940342330) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610245099679) (lf 1152999579327774732) (lf 122610245099679) (lf 122610245099679)) (node (lf 3547567) (lf 999920074696130598) (lf 3547567) (lf 3547567))) (node (node (lf 10551816850933027094542) (lf 8412553054010376405022) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4094107697) (lf 8855464095949909688410) (lf 4094107697) (lf 4094107697)) (node (lf 15638241481) (lf 1153011674090078222) (lf 15638241481) (lf 15638241481)) (node (lf 3391803) (lf 936856487249608764) (lf 3391803) (lf 3391803))) (node (node (lf 783718705347707014) (lf 963865983540903982) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107553867) (lf 846761398985261082) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 6936804516513626652694) (lf 16040911023) (lf 16040911023)) (lf 3228009))) (node (node (node (lf 11476885643) (lf 117656804573236) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 1026932871938015286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804653068439) (lf 140750105632828) (lf 135804653068439) (lf 135804653068439)) (node (lf 1024123) (lf 7305793446681575456800) (lf 1024123) (lf 1024123))) (node (node (lf 5973155865) (lf 1135032459483644004) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 9372026955618059157562) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811075) (lf 7231916387398939181068) (lf 811075) (lf 811075)) (node (lf 3260687) (lf 936853187909369904) (lf 3260687) (lf 3260687))) (node (node (lf 105014031999119) (lf 8855401012569777553438) (lf 105014031999119) (lf 105014031999119)) (node (lf 8338874188302428700867) (lf 9372081023002843512934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133264657432618) (lf 8117423154432903200782) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3293509) (lf 1153030369009254462) (lf 3293509) (lf 3293509))) (node (node (lf 11342766245) (lf 9371972905825460846638) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 124809469231136) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057856721) (lf 122059750555670) (lf 132507057856721) (lf 132507057856721)) (lf 3473779)))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 1400971) (lf 1035930175722176564) (lf 1400971) (lf 1400971)) (node (lf 132505178579089) (lf 1130507971215212582) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 7010609509406131847194) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044522893318) (lf 102263641718842) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3959873587) (lf 1135026961187029046) (lf 3959873587) (lf 3959873587)) (node (lf 12765696388745191309338) (lf 1044959921408114758) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2089087) (lf 936852087592419364) (lf 2089087) (lf 2089087))) (node (node (lf 1269901) (lf 8855220868584682405918) (lf 1269901) (lf 1269901)) (node (lf 8523341871) (lf 9298194953222417596492) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798918) (lf 140752387670028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 936852088934596664) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 1035923578652360750) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 140754333827084) (lf 127007083520195) (lf 127007083520195)) (node (lf 8389501029) (lf 1153006177068728342) (lf 8389501029) (lf 8389501029)) (node (lf 3178841) (lf 1153042464174211142) (lf 3178841) (lf 3178841)))) (node (node (node (lf 204807) (lf 1026907585519583262) (lf 204807) (lf 204807)) (node (lf 1062952877965000868) (lf 981902372551442484) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14698569923) (lf 140749300326448) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 8560036935707285307424) (lf 7852564533) (lf 7852564533))) (node (node (lf 9731956877) (lf 1080976069815566412) (lf 9731956877) (lf 9731956877)) (node (lf 93694038668630720082395158) (lf 8486421110491804434490) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605901) (lf 140754334449752) (lf 68725718605901) (lf 68725718605901)) (node (lf 9408965512754617893054) (lf 936852087726637094) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18144022454295) (lf 86866653528094) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015844126878) (lf 1144046255204073550) (lf 105015844126878) (lf 105015844126878)) (node (lf 108807456308923179341512744) (lf 936833394418073614) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391797) (lf 1044949475108126776) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 8412553062806469427246) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 140752723230734) (lf 14027399367) (lf 14027399367)) (node (lf 7584211023) (lf 6936723451720333836310) (lf 7584211023) (lf 7584211023)) (lf 3490145))) (node (node (node (lf 1006739467) (lf 963865986829303854) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 1144052852273938484) (lf 97318524510351) (lf 97318524510351)) (node (lf 12618104419557713788998) (lf 882808887701962812) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577798361) (lf 8560118000500578123808) (lf 16577798361) (lf 16577798361))) (node (node (lf 84022336846697872777953286) (lf 1080981565829988359) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 8486484160886587736122) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610177982622) (lf 936831195260567564) (lf 122610177982622) (lf 122610177982622)) (node (lf 3227913) (lf 7231952435987167510576) (lf 3227913) (lf 3227913))) (node (node (lf 122606352326811) (lf 9371783745845017919518) (lf 122606352326811) (lf 122606352326811)) (node (lf 1441185969646010416) (lf 9298194960918998990938) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8855486620552901755048) (lf 999895883829346318) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522875) (lf 990906279848017980) (lf 3522875) (lf 3522875))) (node (node (lf 1035923583015338118) (lf 1135002771931119662) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504387) (lf 1022408385615937568) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792662171752) (lf 8117396137233185439766) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3457387))) (node (node (node (lf 1206973497100812292) (lf 125353386082356) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719401) (lf 117653516173366) (lf 3288719401) (lf 3288719401)) (node (lf 9076798002144061571222) (lf 114361960783934) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 8560181050895361425440) (lf 2072827) (lf 2072827))) (node (node (lf 50031738707979) (lf 1144040758250029158) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124085) (lf 1080976068271784012) (lf 4094124085) (lf 4094124085)) (node (lf 1859779) (lf 7231952416195958210572) (lf 1859779) (lf 1859779)) (node (lf 3277079) (lf 7305793455477668479024) (lf 3277079) (lf 3277079))) (node (node (lf 7010483411371519295630) (lf 9298140884738121613342) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11953940559313576148996) (lf 1022399588180606988) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941707) (lf 936857583674245134) (lf 1941707) (lf 1941707)) (node (lf 3260743) (lf 140751448555582) (lf 3260743) (lf 3260743))) (node (node (lf 11879653541) (lf 9372080992216517935150) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 1022408385884373028) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419314353) (lf 999920073622388758) (lf 141303419314353) (lf 141303419314353)) (lf 3449251))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 119852807667764) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 1022424878559035428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8892402629997261095088) (lf 7010483408616565243930) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13758472331) (lf 102263641554998) (lf 13758472331) (lf 13758472331)) (node (lf 11879702697) (lf 138546787237942) (lf 11879702697) (lf 11879702697)) (node (lf 5973401673) (lf 140754334236734) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366109) (lf 1044949473497514016) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698143899) (lf 1144052852273938437) (lf 14698143899) (lf 14698143899)) (node (lf 16980091067) (lf 8855401037858544992332) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280644) (lf 936852085981806604) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244315) (lf 1153030368069730352) (lf 3244315) (lf 3244315))) (node (node (lf 8191210140077751713934) (lf 9371972897029367824414) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13758963909) (lf 1022413881831981068) (lf 13758963909) (lf 13758963909)) (node (lf 1958059) (lf 140751448162318) (lf 1958059) (lf 1958059)) (node (lf 3457357) (lf 140752388079678) (lf 3457357) (lf 3457357)))) (node (node (node (lf 565253) (lf 86864908500999) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 963882476215304244) (lf 12550758539) (lf 12550758539)) (node (lf 1080978823225868432) (lf 140752723427366) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023651) (lf 1153025968546758682) (lf 2023651) (lf 2023651))) (node (node (lf 711647915559436422) (lf 1080966172666970117) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325524332597) (lf 1144039658134208566) (lf 64325524332597) (lf 64325524332597)) (node (lf 122610379350171) (lf 14899871843) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902529086) (lf 1044949473765949476) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1319053) (lf 918821190502875166) (lf 1319053) (lf 1319053)) (node (lf 34638576082975) (lf 1080981565829988430) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394310) (lf 7010438366023221690382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244331) (lf 8117423177522647384120) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 918829986595913774) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 1022413881966198798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177933) (lf 6936696430122569564182) (lf 16175177933) (lf 16175177933)) (node (lf 3359067) (lf 122060556337244) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598041) (lf 1134993975837704197) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 1035947767908483124) (lf 1433647) (lf 1433647)) (node (lf 14832836805) (lf 1022421581366280248) (lf 14832836805) (lf 14832836805)) (node (lf 7986798647) (lf 7231916398394055458848) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 117656804573262) (lf 11879456909) (lf 11879456909)) (node (lf 3825655861) (lf 981886979388588090) (lf 3825655861) (lf 3825655861)) (node (lf 14832853197) (lf 140754334482524) (lf 14832853197) (lf 14832853197)) (node (lf 141304291885296) (lf 999903582021468198) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 34636831121423) (lf 1080950779504148510) (lf 34636831121423) (lf 34636831121423)) (node (lf 1144019321196232862) (lf 8855464093750886432854) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16175145191) (lf 7010483402019495477262) (lf 16175145191) (lf 16175145191)) (node (lf 3424567) (lf 140752388030520) (lf 3424567) (lf 3424567))) (node (node (lf 88859811084653856798556166) (lf 918829986730311726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 846759199962005526) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 1153012774138593302) (lf 8523735119) (lf 8523735119)) (lf 3457381))) (node (node (node (lf 2885804043) (lf 1135002771930857477) (lf 2885804043) (lf 2885804043)) (node (lf 131403519221903) (lf 1035930175722176566) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415303) (lf 124808529936444) (lf 135804250415303) (lf 135804250415303)) (node (lf 15638143161) (lf 8117414157129253093408) (lf 15638143161) (lf 15638143161))) (node (node (lf 14362534022) (lf 1035947770123173978) (lf 14362534022) (lf 14362534022)) (node (lf 94905178124557991190806554) (lf 8855464078357723643962) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 23623073880) (lf 7305631306099873546252) (lf 23623073880) (lf 23623073880)) (node (lf 3195149) (lf 1153022671488221232) (lf 3195149) (lf 3195149))) (node (node (lf 122606352326799) (lf 9298077834343338311710) (lf 122606352326799) (lf 122606352326799)) (node (lf 4765294659) (lf 8855473108646722584676) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 8560117990604973473806) (lf 892971) (lf 892971)) (node (lf 3473729) (lf 1153040264479834172) (lf 3473729) (lf 3473729))) (node (node (lf 7046766631) (lf 9371909855430677545006) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 1022421579755667488) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303419363561) (lf 936853186164539414) (lf 141303419363561) (lf 141303419363561)) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 3154468875) (lf 138546787041332) (lf 3154468875) (lf 3154468875)) (node (lf 61028197523471) (lf 140752723410980) (lf 61028197523471) (lf 61028197523471)) (node (lf 974965) (lf 8560009910810986151962) (lf 974965) (lf 974965))) (node (node (lf 1679501) (lf 126452897726518) (lf 1679501) (lf 1679501)) (node (lf 132503030849681) (lf 1035945568885194806) (lf 132503030849681) (lf 132503030849681)) (node (lf 1777879) (lf 1022438074846249028) (lf 1777879) (lf 1777879)) (node (lf 14020088513050138345532) (lf 1153042461624074272) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 102815008776331) (lf 783713200205316126) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341807) (lf 8486484170782192386124) (lf 4228341807) (lf 4228341807)) (node (lf 128108474179749) (lf 936856484028383244) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490079) (lf 140751448440880) (lf 3490079) (lf 3490079))) (node (node (lf 270367) (lf 9372026940224896368670) (lf 270367) (lf 270367)) (node (lf 1026932878649893058) (lf 1022424876948422668) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2056363) (lf 140752387686414) (lf 2056363) (lf 2056363)) (node (lf 3440975) (lf 972891882009591878) (lf 3440975) (lf 3440975)))) (node (node (node (lf 319495) (lf 837756396002066437) (lf 319495) (lf 319495)) (node (lf 12685025445) (lf 1080976068271767604) (lf 12685025445) (lf 12685025445)) (node (lf 6107586627) (lf 1022420481317765168) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 140752387784730) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 1144016568994218042) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966136882) (lf 1135039055815114806) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956933029675162) (lf 17181573219) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358887615) (lf 8560081975002093977638) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14832377997) (lf 1026907583170379806) (lf 14832377997) (lf 14832377997)) (node (lf 69823216672815) (lf 1135026961187029070) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870067985174806694) (lf 8117243010447808053262) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457327) (lf 936856486981173304) (lf 3457327) (lf 3457327))) (node (node (lf 10773132748219717271556) (lf 1080959575597170734) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 4899528773) (lf 1022424877082640398) (lf 4899528773) (lf 4899528773)) (node (lf 1941733) (lf 936836693489877014) (lf 1941733) (lf 1941733)) (node (lf 3490139) (lf 140753059315816) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384583) (lf 95661001654277) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 1080989262411497524) (lf 34637904994319) (lf 34637904994319)) (node (lf 120960776290500) (lf 1022438074040942648) (lf 120960776290500) (lf 120960776290500)) (node (lf 2023639) (lf 8560081971703559094304) (lf 2023639) (lf 2023639))) (node (node (lf 14027202705) (lf 131950455947342) (lf 14027202705) (lf 14027202705)) (node (lf 11511025036863824265240) (lf 1144016568389845050) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2072797) (lf 140753059471464) (lf 2072797) (lf 2072797)) (node (lf 3293443) (lf 1044949473900167206) (lf 3293443) (lf 3293443))) (node (node (lf 34636696838159) (lf 837756397344473118) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228325425) (lf 9298239994716249522262) (lf 4228325425) (lf 4228325425)) (node (lf 15638257833) (lf 999887087736193038) (lf 15638257833) (lf 15638257833)) (node (lf 3277113) (lf 999903583497863228) (lf 3277113) (lf 3277113))) (node (node (lf 96218610196643) (lf 8855355985369596788782) (lf 96218610196643) (lf 96218610196643)) (node (lf 1663051) (lf 1022435872735952918) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 936845489583030294) (lf 17114734831) (lf 17114734831)) (lf 3539303))) (node (node (node (lf 10403045515) (lf 102263641554996) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 112155421147190) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 118211661586583) (lf 1044938474623098940) (lf 118211661586583) (lf 118211661586583)) (node (lf 135255501242552) (lf 8117423164328507850784) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 5972893719) (lf 1135026961925505114) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 9298194943326812946490) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520221224992) (lf 936839991353720844) (lf 193520221224992) (lf 193520221224992)) (node (lf 3162383) (lf 8117414165925346115632) (lf 3162383) (lf 3162383))) (node (node (lf 105014032031887) (lf 1080950779504345118) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624729795) (lf 9372026978707803340900) (lf 13624729795) (lf 13624729795)) (node (lf 811083) (lf 999902480899211278) (lf 811083) (lf 811083)) (node (lf 3195205) (lf 1153049060572987452) (lf 3195205) (lf 3195205))) (node (node (lf 3825606697) (lf 9371927869829187059758) (lf 3825606697) (lf 3825606697)) (node (lf 12249124504285601153036) (lf 124808529707040) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 141303419363505) (lf 936856484699471894) (lf 141303419363505) (lf 141303419363505)) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 1433771) (lf 963872580610506804) (lf 1433771) (lf 1433771)) (node (lf 1504262753983447054) (lf 1022420480646676518) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 974947) (lf 999895884634652698) (lf 974947) (lf 974947))) (node (node (lf 43433863667727) (lf 918836583665713157) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 1026940568519524406) (lf 1466419) (lf 1466419)) (node (lf 51133398278171) (lf 1022435875957178438) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609606910140) (lf 1153018272636338212) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10805797005) (lf 7895990176750040891422) (lf 10805797005) (lf 10805797005)) (node (lf 4228309023) (lf 9298185946023162839116) (lf 4228309023) (lf 4228309023)) (node (lf 1062975421309026468) (lf 1044949472155336716) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227941) (lf 140752387964976) (lf 3227941) (lf 3227941))) (node (node (lf 10805821584) (lf 95662746533934) (lf 10805821584) (lf 10805821584)) (node (lf 56630151012419) (lf 1022438071088152588) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584194661) (lf 7305604289999667413014) (lf 7584194661) (lf 7584194661)) (node (lf 3408215) (lf 8117540278809540624454) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1368199) (lf 86870478929950) (lf 1368199) (lf 1368199)) (node (lf 15906250893) (lf 125351037091892) (lf 15906250893) (lf 15906250893)) (node (lf 1728707) (lf 1022435874480783408) (lf 1728707) (lf 1728707)) (node (lf 1126035161941164210) (lf 6789149504627947126816) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214731789) (lf 963882479503720524) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930775) (lf 7896125300132025040954) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810525) (lf 1044959922616074328) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 8117396146029278461990) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1810621) (lf 1144001175226843166) (lf 1810621) (lf 1810621)) (node (lf 140200551866543) (lf 1080990361923141710) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243913) (lf 6493947546356924235790) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260721) (lf 972891881070067768) (lf 3260721) (lf 3260721))) (node (node (lf 15369281699) (lf 837765193437495342) (lf 15369281699) (lf 15369281699)) (node (lf 7047028805) (lf 1022438071222370318) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 1153009475603660822) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 1153049062720471132) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646761) (lf 95666571952174) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 1144040757645852724) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48934106488855) (lf 140754334187576) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249001705) (lf 7231952427191074488352) (lf 17249001705) (lf 17249001705))) (node (node (lf 30238650343447) (lf 1026938371845161046) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638710399003) (lf 9298122885732774887482) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699612319) (lf 5903633720499123699724) (lf 140202699612319) (lf 140202699612319)) (node (lf 3383707) (lf 1153042462026727462) (lf 3383707) (lf 3383707))) (node (node (lf 88521357615255) (lf 8486340030305348829214) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094107681) (lf 9298185953719744233562) (lf 4094107681) (lf 4094107681)) (node (lf 15638241449) (lf 999890386271125518) (lf 15638241449) (lf 15638241449)) (node (lf 3440955) (lf 1153029269363392572) (lf 3440955) (lf 3440955))) (node (node (lf 8486285992611741450374) (lf 981880382318821422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 1022420479841370138) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 7010591492808599076886) (lf 17114718383) (lf 17114718383)) (lf 3309929))) (node (node (node (lf 13624369291) (lf 119855827861556) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 1080976068271767606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116066455) (lf 140752723607612) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 936856485370560544) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 1144039658738401380) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 9372080998813587701818) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811043) (lf 7305703363693911605260) (lf 811043) (lf 811043)) (node (lf 3162391) (lf 8117423173124600873008) (lf 3162391) (lf 3162391))) (node (node (lf 122606218043535) (lf 9298122870339612098590) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 9372081028500401651824) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 999903580410855438) (lf 1958125) (lf 1958125)) (node (lf 3342661) (lf 972891881472720958) (lf 3342661) (lf 3342661))) (node (node (lf 11879653543) (lf 8855473078959908634670) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301381) (lf 1044959918857977888) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057856689) (lf 1044949472826425366) (lf 132507057856689) (lf 132507057856689)) (lf 3506547)))) (node (node (node (node (lf 1597603) (lf 86870478536709) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 1080966172666970164) (lf 11745452195) (lf 11745452195)) (node (lf 131955422757064) (lf 1022424878693253158) (lf 131955422757064) (lf 131955422757064)) (node (lf 811059) (lf 936852086921330714) (lf 811059) (lf 811059))) (node (node (lf 87420906365067) (lf 963872583899070522) (lf 87420906365067) (lf 87420906365067)) (node (lf 12550824099) (lf 1144034160575987766) (lf 12550824099) (lf 12550824099)) (node (lf 104576584816600607743361050) (lf 140752723689542) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1720444884832141422) (lf 1153024869706203172) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1548443) (lf 9297942726354516951070) (lf 1548443) (lf 1548443)) (node (lf 8523341855) (lf 9371981929517390020684) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563847118798886) (lf 5682272792713718054926) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211559) (lf 8117414170323392626744) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 1080959575597154350) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1022399588314824718) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693645) (lf 6051252714582900473878) (lf 7315693645) (lf 7315693645)) (node (lf 3211609) (lf 140752388145222) (lf 3211609) (lf 3211609)))) (node (node (node (lf 204805) (lf 1035914784774340638) (lf 204805) (lf 204805)) (node (lf 1062946280492531852) (lf 1080981565829988404) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14564352197) (lf 140752723509296) (lf 14564352197) (lf 14564352197)) (node (lf 8523800679) (lf 1153012774809681952) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715087) (lf 1135019264605519877) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855654) (lf 8855355991966666555450) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369933) (lf 138003609256028) (lf 8389369933) (lf 8389369933)) (node (lf 17249067261) (lf 999902482509824038) (lf 17249067261) (lf 17249067261))) (node (node (lf 18144022454287) (lf 963857187447685150) (lf 18144022454287) (lf 18144022454287)) (node (lf 139650796044462) (lf 1144052852273938510) (lf 139650796044462) (lf 139650796044462)) (node (lf 13282128667113555558440) (lf 1153006176531857422) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424565) (lf 140751448506424) (lf 3424565) (lf 3424565))) (node (node (lf 56628540153895) (lf 8486340039101441851438) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270279) (lf 140747018821646) (lf 14564270279) (lf 14564270279)) (node (lf 7584210991) (lf 7010510428015306260502) (lf 7584210991) (lf 7584210991)) (lf 3514795))) (node (node (node (lf 1812045835) (lf 981880385338818606) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155303) (lf 918836583665713206) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419007622332438) (lf 1022424880169648188) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577667257) (lf 1153022670414479392) (lf 16577667257) (lf 16577667257))) (node (node (lf 84023517438318590189256710) (lf 1080981567373705302) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665770) (lf 8855419042361449857082) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144036915530088606) (lf 936833394283855884) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260681) (lf 936849889374437424) (lf 3260681) (lf 3260681))) (node (node (lf 88521357582479) (lf 918821190637289502) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441185969646010400) (lf 9371981937213971415130) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 909421) (lf 1153018271159943182) (lf 909421) (lf 909421)) (node (lf 3350935) (lf 122059750867004) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 1144009971320078382) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 1022413883174158368) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992432) (lf 8560117995003019984918) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3285391))) (node (node (node (lf 9887797105876965343236) (lf 126452897726516) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703087) (lf 119852807864374) (lf 7583703087) (lf 7583703087)) (node (lf 9076770979996205891734) (lf 124808529952830) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 1153030366995988512) (lf 2089211) (lf 2089211))) (node (node (lf 10404224882845061103626) (lf 1135039055815114757) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8389107771) (lf 1135019264605536332) (lf 8389107771) (lf 8389107771)) (node (lf 1859747) (lf 7305739392490930634764) (lf 1859747) (lf 1859747)) (node (lf 3293463) (lf 936856486444302384) (lf 3293463) (lf 3293463))) (node (node (lf 8191075032088930599054) (lf 9371927861033094037534) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953940561512800755716) (lf 1022401787203895308) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941675) (lf 1153030365788028942) (lf 1941675) (lf 1941675)) (node (lf 3293511) (lf 999917877283455038) (lf 3293511) (lf 3293511))) (node (node (lf 12416524453) (lf 102258474139700) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 1022413883442593828) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789224625) (lf 1153042460952985622) (lf 132506789224625) (lf 132506789224625)) (lf 3187075))))) (node (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 125351036895284) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1022425978070679588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818464107209818288) (lf 7305631313796454940698) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13758472331) (lf 9060335670) (lf 13758472331) (lf 13758472331)) (node (lf 11879702673) (lf 139646433083446) (lf 11879702673) (lf 11879702673)) (node (lf 5973401625) (lf 1022425980218163268) (lf 5973401625) (lf 5973401625)) (node (lf 14020088513050675347548) (lf 140751448309792) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627467) (lf 1144052852273938439) (lf 12550627467) (lf 12550627467)) (node (lf 2072765) (lf 9298122895628379537484) (lf 2072765) (lf 2072765)) (node (lf 107598678076773038304280612) (lf 1153024868095590412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277083) (lf 990906279042711600) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 8855473070163815612446) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 846753702403866636) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859787) (lf 1153040261392826382) (lf 1859787) (lf 1859787)) (node (lf 3490125) (lf 1153049060707205182) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1105927) (lf 86870478716958) (lf 1105927) (lf 1105927)) (node (lf 12685025451) (lf 981896874993221684) (lf 12685025451) (lf 12685025451)) (node (lf 1728595) (lf 140754334040102) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 122059750588442) (lf 2023635) (lf 2023635))) (node (node (lf 783705509597364358) (lf 1080966172666970119) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864357) (lf 1080990361923141686) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610245066907) (lf 15235530960) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358953183) (lf 140751448342564) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1548449) (lf 86866653511710) (lf 1548449) (lf 1548449)) (node (lf 69823216705583) (lf 1135024762163740750) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394278) (lf 7231799294908138962958) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359023) (lf 8560145035292481929272) (lf 3359023) (lf 3359023))) (node (node (lf 12013887651) (lf 95662746550318) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575462789254) (lf 1022418280012775438) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1974509) (lf 7010483406417541988374) (lf 1974509) (lf 1974509)) (node (lf 3391835) (lf 140752254009436) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598057) (lf 1134993975837704199) (lf 598057) (lf 598057)) (node (lf 26941189349391) (lf 1080983764853276724) (lf 26941189349391) (lf 26941189349391)) (node (lf 1810649) (lf 1022424879901212728) (lf 1810649) (lf 1810649)) (node (lf 7986667575) (lf 936845490254118944) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 119855827861582) (lf 14026940557) (lf 14026940557)) (node (lf 3825655849) (lf 1035930175722340410) (lf 3825655849) (lf 3825655849)) (node (lf 16980353243) (lf 17181687907) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 1153025969352065062) (lf 3162371) (lf 3162371))) (node (node (lf 17044242358287) (lf 1134993975837900830) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228358201) (lf 9298185951520720978006) (lf 4228358201) (lf 4228358201)) (node (lf 132506789404873) (lf 7305631307199385174030) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473719) (lf 7305766440476973973564) (lf 3473719) (lf 3473719))) (node (node (lf 88859811120682653817520134) (lf 7896125293534955274286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 1022420479572934678) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 6789194535126662774806) (lf 8523735087) (lf 8523735087)) (lf 3408231))) (node (node (node (lf 2885902347) (lf 1135002772669693998) (lf 2885902347) (lf 2885902347)) (node (lf 105015105904783) (lf 1080966172666970166) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441649815) (lf 972880880249536572) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753999036632) (lf 999902482107170848) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 117658348609670) (lf 1080983766396960858) (lf 117658348609670) (lf 117658348609670)) (node (lf 105016045559987) (lf 9298185936127558189114) (lf 105016045559987) (lf 105016045559987)) (node (lf 193520221224992) (lf 936836692818788364) (lf 193520221224992) (lf 193520221224992)) (node (lf 3244301) (lf 7010609521500759752752) (lf 3244301) (lf 3244301))) (node (node (lf 122608365609119) (lf 9371864810638310735902) (lf 122608365609119) (lf 122608365609119)) (node (lf 5570617411) (lf 9298194966416557129828) (lf 5570617411) (lf 5570617411)) (node (lf 909411) (lf 1153022669206519822) (lf 909411) (lf 909411)) (node (lf 3522881) (lf 999920076172525628) (lf 3522881) (lf 3522881))) (node (node (lf 3288670245) (lf 8486484154289517969454) (lf 3288670245) (lf 3288670245)) (node (lf 59929625468941) (lf 1130507970812559392) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507192074449) (lf 8117423158830949711894) (lf 132507192074449) (lf 132507192074449)) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 3959775267) (lf 139646432886836) (lf 3959775267) (lf 3959775267)) (node (lf 1504262753983479878) (lf 1022413883576811558) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 958563) (lf 1153009475872096282) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 131950455947318) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 1080981565829988406) (lf 16174686377) (lf 16174686377)) (node (lf 14564384969) (lf 124809469526084) (lf 14564384969) (lf 14564384969)) (node (lf 114852565098911132447113276) (lf 140752387833888) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 120409073901723) (lf 6862972508620426952734) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341791) (lf 8855419052257054507084) (lf 4228341791) (lf 4228341791)) (node (lf 1062977070778040516) (lf 972891878117277708) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522847) (lf 1153040263674527792) (lf 3522847) (lf 3522847))) (node (node (lf 270361) (lf 9372080983420424912926) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 1022425976460066828) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 5903651740395191353366) (lf 1663147) (lf 1663147)) (node (lf 3457359) (lf 990906280519106630) (lf 3457359) (lf 3457359)))) (node (node (node (lf 581639) (lf 837756396002066439) (lf 581639) (lf 581639)) (node (lf 11879620749) (lf 1135019264605519924) (lf 11879620749) (lf 11879620749)) (node (lf 6107586579) (lf 1022421580829409328) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 6789140497428692369440) (lf 1859795) (lf 1859795))) (node (node (lf 1140973581) (lf 112159246368844) (lf 1140973581) (lf 1140973581)) (node (lf 11363716799950764785700) (lf 1144046255204073526) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9224371956933029609626) (lf 17181728976) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304358756543) (lf 1153018272770555942) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14832607393) (lf 1035914782559338526) (lf 14832607393) (lf 14832607393)) (node (lf 69823216672799) (lf 1080989262411497550) (lf 69823216672799) (lf 69823216672799)) (node (lf 1908841) (lf 999881590177972238) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 8560172056890246201400) (lf 3506479) (lf 3506479))) (node (node (lf 10773348921001831055364) (lf 1135002771930923054) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286983) (lf 1022425976594284558) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 8117288050842128351254) (lf 16980484301) (lf 16980484301)) (node (lf 3539291) (lf 1153042465382170712) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646727) (lf 95666571755566) (lf 1646727) (lf 1646727)) (node (lf 25841409253391) (lf 1135032458745249844) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 138003608961080) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 1153018272367902752) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 138547525812302) (lf 1812127763) (lf 1812127763)) (node (lf 1515688) (lf 8043744288718243676218) (lf 1515688) (lf 1515688)) (node (lf 16980353229) (lf 140754334580840) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 140751448358950) (lf 3416479) (lf 3416479))) (node (node (lf 10551816850933027127318) (lf 7896044219945569435678) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4228325409) (lf 9372026971011221946454) (lf 4228325409) (lf 4228325409)) (node (lf 16175145189) (lf 8560009904213916385294) (lf 16175145189) (lf 16175145189)) (node (lf 3309881) (lf 8560145037491505184828) (lf 3309881) (lf 3309881))) (node (node (lf 127005338443943) (lf 9298077843139431333934) (lf 127005338443943) (lf 127005338443943)) (node (lf 5302231115) (lf 140754333909014) (lf 5302231115) (lf 5302231115)) (node (lf 16175194287) (lf 999895884366217238) (lf 16175194287) (lf 16175194287)) (lf 3178857))) (node (node (node (lf 11476787339) (lf 112159246352436) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 963882476215304246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068487) (lf 1044959920737026108) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753059381432) (lf 999903581618815008) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 3825475609) (lf 1144034161180262490) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 9371981919621785370682) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 6789194529629104635916) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 999902483180912688) (lf 3211535) (lf 3211535))) (node (node (lf 122606218076303) (lf 1134993975838097438) (lf 122606218076303) (lf 122606218076303)) (node (lf 14161600707) (lf 9372081021903331885156) (lf 14161600707) (lf 14161600707)) (node (lf 811051) (lf 1153024868229808142) (lf 811051) (lf 811051)) (node (lf 3227973) (lf 936857586895470654) (lf 3227973) (lf 3227973))) (node (node (lf 7046832169) (lf 8486529190285791756334) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 1022435873407041568) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191877809) (lf 1153030366324899862) (lf 132507191877809) (lf 132507191877809)) (lf 3391859)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 981886979388424244) (lf 1400995) (lf 1400995)) (node (lf 12322920480632667160590) (lf 1130506871703568422) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974931) (lf 1153018271965249562) (lf 974931) (lf 974931))) (node (node (lf 81604190059559036492267526) (lf 918836583665713159) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3691421747) (lf 1035947767908483126) (lf 3691421747) (lf 3691421747)) (node (lf 12765696388745191374922) (lf 1022438074980466758) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1153060609606779068) (lf 936849888569131044) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12684894363) (lf 8043564129339985739806) (lf 12684894363) (lf 12684894363)) (node (lf 8523341879) (lf 9371972922318135263308) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 140751448145932) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 1153049059767681072) (lf 3260709) (lf 3260709))) (node (node (lf 1335331) (lf 981880382318608430) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 124809469067276) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 936833394954944534) (lf 8389533805) (lf 8389533805)) (node (lf 3424599) (lf 1153040265150922822) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 963857190736281630) (lf 1630343) (lf 1630343)) (node (lf 12684927117) (lf 138546787237940) (lf 12684927117) (lf 12684927117)) (node (lf 14698602707) (lf 1022438073504071728) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 936839992695898144) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473613) (lf 981896878013235276) (lf 3288473613) (lf 3288473613)) (node (lf 31339772698647) (lf 8043699252721969889338) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869901) (lf 140751984681048) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099734106302) (lf 8560118003799113007142) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990895282853200012) (lf 837756396002263070) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200551866527) (lf 1135033558256894030) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454243881) (lf 7010456380421731205134) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309873) (lf 990906279579582520) (lf 3309873) (lf 3309873))) (node (node (lf 15369314469) (lf 7896044228741662457902) (lf 15369314469) (lf 15369314469)) (node (lf 7047159881) (lf 1044959917650018318) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 6789140491931134230550) (lf 7584211047) (lf 7584211047)) (lf 3440993))) (node (node (node (lf 109962438246534) (lf 963865983540641797) (lf 109962438246534) (lf 109962438246534)) (node (lf 91277957943850287122169870) (lf 1135039055815114804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 47834326425623) (lf 855787289937690684) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249001689) (lf 936849888300695584) (lf 17249001689) (lf 17249001689))) (node (node (lf 30238650327059) (lf 1035945571099918422) (lf 30238650327059) (lf 30238650327059)) (node (lf 33539064422427) (lf 9371909862027747311674) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202699579551) (lf 6493929530858903093260) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178761) (lf 6936804530807277813808) (lf 3178761) (lf 3178761))) (node (node (lf 88521357615247) (lf 8855274911780210950174) (lf 88521357615247) (lf 88521357615247)) (node (lf 4094042145) (lf 9371972930014716657754) (lf 4094042145) (lf 4094042145)) (node (lf 16175145161) (lf 1153012773601722382) (lf 16175145161) (lf 16175145161)) (node (lf 3473723) (lf 1153030368875036732) (lf 3473723) (lf 3473723))) (node (node (lf 1035920284480454790) (lf 1035923578652573742) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698520779) (lf 1022424877887946778) (lf 14698520779) (lf 14698520779)) (node (lf 1144046262788341934) (lf 7231952421693516349462) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3359083))) (node (node (node (lf 7453250302387237781643) (lf 125351036878853) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1135019264605519926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 140754334220348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007707) (lf 8560172043696106668064) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 1080990363466727526) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 963882476215320652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876195) (lf 936845488911941644) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 999903582692556848) (lf 3211543) (lf 3211543))) (node (node (lf 122608365592727) (lf 9371909846634584522782) (lf 122608365592727) (lf 122608365592727)) (node (lf 11953832472922519257092) (lf 138001326563388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941731) (lf 1153025967741452302) (lf 1941731) (lf 1941731)) (node (lf 3162439) (lf 990906279982235710) (lf 3162439) (lf 3162439))) (node (node (lf 12416524455) (lf 9298194936729743179822) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323589) (lf 140752723378208) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347153) (lf 140751448227862) (lf 141303419347153) (lf 141303419347153)) (lf 3539315)))) (node (node (node (node (lf 106663500660870) (lf 138547525812229) (lf 106663500660870) (lf 106663500660870)) (node (lf 12550791339) (lf 1135009369000722484) (lf 12550791339) (lf 12550791339)) (node (lf 114912656949392) (lf 1022425978204897318) (lf 114912656949392) (lf 114912656949392)) (node (lf 679987) (lf 1153024869035114522) (lf 679987) (lf 679987))) (node (node (lf 96217938927759) (lf 981886982408585274) (lf 96217938927759) (lf 96217938927759)) (node (lf 12483715234) (lf 1035953265466703926) (lf 12483715234) (lf 12483715234)) (node (lf 12765696388194831515674) (lf 140754334302278) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 1153025969217847332) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1810587) (lf 9371729702649489375262) (lf 1810587) (lf 1810587)) (node (lf 34638576148527) (lf 9298239989218691383372) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563297027211302) (lf 5903633721598635327502) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 999902483717783608) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 1135002771930906670) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 1022405085873045518) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501005) (lf 6125039690877872898070) (lf 8389501005) (lf 8389501005)) (node (lf 3227993) (lf 990910679236706392) (lf 3227993) (lf 3227993)))) (node (node (node (lf 204817) (lf 1080950779503951877) (lf 204817) (lf 204817)) (node (lf 1062952877965000844) (lf 1135024762163740724) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1777875) (lf 140754334122032) (lf 1777875) (lf 1777875)) (node (lf 8523800663) (lf 6789194540624220913696) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456911) (lf 1135019264605519879) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 9298077849736501100602) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853197) (lf 1044959922884509788) (lf 14832853197) (lf 14832853197)) (node (lf 141304359002353) (lf 1153024869840420902) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 34636831121435) (lf 981871586225602590) (lf 34636831121435) (lf 34636831121435)) (node (lf 139650796044446) (lf 8855419057754612645974) (lf 139650796044446) (lf 139650796044446)) (node (lf 13282160193960214593576) (lf 6125039686479826386958) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3473717) (lf 999920075904090168) (lf 3473717) (lf 3473717))) (node (node (lf 56628540137507) (lf 8855274920576303972398) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638012103) (lf 140754333843470) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 936839992024809494) (lf 8523735143) (lf 8523735143)) (lf 3539297))) (node (node (node (lf 2885787659) (lf 1026916381612605486) (lf 2885787659) (lf 2885787659)) (node (lf 97318524477583) (lf 102259816349750) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748167) (lf 891816086956720188) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248887001) (lf 7010609512704666730528) (lf 17248887001) (lf 17248887001))) (node (node (lf 84023517546404981246148614) (lf 1135024762902249558) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665754) (lf 9298140900131284402234) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139652943790238) (lf 6493974566855176880140) (lf 139652943790238) (lf 139652943790238)) (node (lf 3293449) (lf 8117396151526836600880) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282391) (lf 7896125284738862252062) (lf 105014166282391) (lf 105014166282391)) (node (lf 1441185969645944864) (lf 9298239996915272777818) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 893027) (lf 7231952417295469838350) (lf 893027) (lf 893027)) (node (lf 3375425) (lf 1044949475376562236) (lf 3375425) (lf 3375425))) (node (node (lf 2751782949) (lf 8043744282121173909550) (lf 2751782949) (lf 2751782949)) (node (lf 981896882577490058) (lf 1022418281220735008) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1657386792662171696) (lf 7010609507207108591638) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3375473))) (node (node (node (lf 1207006482449645572) (lf 131950455947316) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7583703081) (lf 125351037091894) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002144061472918) (lf 138003609010238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 972891879459455008) (lf 2056411) (lf 2056411))) (node (node (lf 10404368998033136959498) (lf 1135039055815114759) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 68723570860085) (lf 1144026463994495052) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 936849886958518284) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 8560172052492199690288) (lf 3326231) (lf 3326231))) (node (node (lf 8191210140627843104918) (lf 8486529181489698734110) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758931139) (lf 1022405085738827788) (lf 13758931139) (lf 13758931139)) (node (lf 1958115) (lf 972891878251495438) (lf 1958115) (lf 1958115)) (node (lf 3342663) (lf 1153040264614051902) (lf 3342663) (lf 3342663))) (node (node (lf 15637749925) (lf 112155286749236) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 1022418281489170468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419117745) (lf 140752387751958) (lf 141303419117745) (lf 141303419117745)) (lf 3219847))))) (node (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 3154468899) (lf 126450682740788) (lf 3154468899) (lf 3154468899)) (node (lf 8707854109071898083468) (lf 124808529739812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818464106941382832) (lf 936836693758312474) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1187981) (lf 117656804573238) (lf 1187981) (lf 1187981)) (node (lf 16174686383) (lf 981902372551442486) (lf 16174686383) (lf 16174686383)) (node (lf 1549287205854838808) (lf 124808530001988) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14020088513050675347516) (lf 1153040262600785952) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698111115) (lf 1144052852877934716) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 9371909871923351961676) (lf 1564735) (lf 1564735)) (node (lf 107598382910851810972958756) (lf 936853185493450764) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3408159) (lf 122059750768688) (lf 3408159) (lf 3408159))) (node (node (lf 2214846489) (lf 9298194927933650157598) (lf 2214846489) (lf 2214846489)) (node (lf 15369576645) (lf 1022420478901846028) (lf 15369576645) (lf 15369576645)) (node (lf 1859755) (lf 999920073085517838) (lf 1859755) (lf 1859755)) (node (lf 3359055) (lf 122059750932548) (lf 3359055) (lf 3359055)))) (node (node (node (lf 122887) (lf 86865042718725) (lf 122887) (lf 122887)) (node (lf 11879669901) (lf 1026932871938015284) (lf 11879669901) (lf 11879669901)) (node (lf 6107619411) (lf 1022418282294476848) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1044949473094860826) (lf 2023603) (lf 2023603))) (node (node (lf 783713206245908614) (lf 1080966174210916410) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11363464596172608782372) (lf 1135033558256894006) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122610245001371) (lf 16846143696) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358953151) (lf 6789194543922755797030) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1810593) (lf 963857187447668766) (lf 1810593) (lf 1810593)) (node (lf 69823216705567) (lf 1026940568519524430) (lf 69823216705567) (lf 69823216705567)) (node (lf 8781695141208057757862) (lf 7305586271203111387150) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408175) (lf 1153025970560024632) (lf 3408175) (lf 3408175))) (node (node (lf 8338730055520019054755) (lf 981880382318624814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575395639430) (lf 846754801915494414) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 7231844335302459260950) (lf 16980484325) (lf 16980484325)) (node (lf 3440987) (lf 127558248693864) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760605869320014184452) (lf 1134993976576671774) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 1135026961187029044) (lf 34637904994343) (lf 34637904994343)) (node (lf 1777861) (lf 1022425979412856888) (lf 1777861) (lf 1777861)) (node (lf 2089207) (lf 8117360113933724549152) (lf 2089207) (lf 2089207))) (node (node (lf 11879587985) (lf 125353386082382) (lf 11879587985) (lf 11879587985)) (node (lf 3825639465) (lf 1080966172667134010) (lf 3825639465) (lf 3825639465)) (node (lf 16980353229) (lf 17181728990) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 1153030367398641702) (lf 3195139) (lf 3195139))) (node (node (lf 34636696870935) (lf 1144001175226859550) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228358193) (lf 9371972927815693402198) (lf 4228358193) (lf 4228358193)) (node (lf 132506789404841) (lf 936836692953006094) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506487) (lf 936853188714676284) (lf 3506487) (lf 3506487))) (node (node (lf 88859811120685952419553286) (lf 8043699246124900122670) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638077641) (lf 1022424877619511318) (lf 15638077641) (lf 15638077641)) (node (lf 7449731119) (lf 7010555464011580047382) (lf 7449731119) (lf 7449731119)) (lf 3424615))) (node (node (node (lf 9597722763) (lf 1144009971924451374) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 1135009369000722486) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609976631495) (lf 990895278759051324) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753999036600) (lf 1153024869437767712) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 2214797335) (lf 1135026961187028997) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559979) (lf 9371972912422530613306) (lf 105016045559979) (lf 105016045559979)) (node (lf 23623073824) (lf 7231862344203410636812) (lf 23623073824) (lf 23623073824)) (node (lf 3260685) (lf 7231970450385677025328) (lf 3260685) (lf 3260685))) (node (node (lf 105014032031895) (lf 963857187447881758) (lf 105014032031895) (lf 105014032031895)) (node (lf 13356277955) (lf 9371981942711529554020) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 7010609502809062080526) (lf 909387) (lf 909387)) (node (lf 3547567) (lf 1153042463503122492) (lf 3547567) (lf 3547567))) (node (node (lf 3825541157) (lf 8855419035764380090414) (lf 3825541157) (lf 3825541157)) (node (lf 12249124504285601153092) (lf 1022424878290599968) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 132507192074417) (lf 999903580947726358) (lf 132507192074417) (lf 132507192074417)) (lf 3506545)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 918836583665713204) (lf 3959775243) (lf 3959775243)) (node (lf 1504245711217672206) (lf 1022418281623388198) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 958547) (lf 7010555466210603302938) (lf 958547) (lf 958547))) (node (node (lf 43432789811215) (lf 138547525812278) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686353) (lf 1135024762163740726) (lf 16174686353) (lf 16174686353)) (node (lf 1777865) (lf 140752723673156) (lf 1777865) (lf 1777865)) (node (lf 141304224522429) (lf 6789194542823244169252) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 981886983952621706) (lf 7527055295275178770462) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8523341883) (lf 9298140910026889052236) (lf 8523341883) (lf 8523341883)) (node (lf 1062977070778040484) (lf 990906276626792460) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178789) (lf 999920075367219248) (lf 3178789) (lf 3178789))) (node (node (lf 270353) (lf 837765192095268910) (lf 270353) (lf 270353)) (node (lf 56630151028807) (lf 124808529543180) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023323630321834) (lf 6493947550754970746902) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490127) (lf 122059750948934) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171591) (lf 837756401169678366) (lf 1171591) (lf 1171591)) (node (lf 12685025421) (lf 1144026463994478644) (lf 12685025421) (lf 12685025421)) (node (lf 1761491) (lf 1022424879364341808) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 936838893184253984) (lf 1859763) (lf 1859763))) (node (node (lf 2214731791) (lf 963882476215304197) (lf 2214731791) (lf 2214731791)) (node (lf 31339772796951) (lf 1144052852273938486) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224362949183415074970) (lf 17181573243) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204310257855) (lf 6936804525309719674918) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1548429) (lf 1080950779504132126) (lf 1548429) (lf 1548429)) (node (lf 69823216607263) (lf 1135032458745249870) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454243941) (lf 1153003977508569102) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522863) (lf 8117459206319666413624) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414891845003001860) (lf 1144009971319881774) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 124808529559566) (lf 7047028807) (lf 7047028807)) (node (lf 2072813) (lf 999887088273063958) (lf 2072813) (lf 2072813)) (node (lf 3318163) (lf 140752388292696) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384593) (lf 837765197262700590) (lf 1384593) (lf 1384593)) (node (lf 34637770743823) (lf 1144039658134208564) (lf 34637770743823) (lf 34637770743823)) (node (lf 48934106587207) (lf 1044959920468590648) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783959) (lf 6936804522011184791584) (lf 17114783959) (lf 17114783959))) (node (node (lf 5570256915) (lf 139647037456462) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 8486466146488078221370) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 936826797213990924) (lf 140202699612375) (lf 140202699612375)) (node (lf 3514795) (lf 1153040263003439142) (lf 3514795) (lf 3514795))) (node (node (lf 10551816850933027127310) (lf 8043618172535514284062) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228259873) (lf 9372081014206750490710) (lf 4228259873) (lf 4228259873)) (node (lf 132506789388489) (lf 1153009475066789902) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359035) (lf 1153025970828460092) (lf 3359035) (lf 3359035))) (node (node (lf 127005338427555) (lf 9371864819434403758126) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 1022405086678351898) (lf 6107537483) (lf 6107537483)) (node (lf 17114718439) (lf 1153018271696814102) (lf 17114718439) (lf 17114718439)) (lf 3211625))) (node (node (node (lf 13624270987) (lf 9060335668) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 981896874993221686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976533143) (lf 1130531062436134972) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056315) (lf 1153025968949411872) (lf 2056315) (lf 2056315))) (node (node (lf 5972959257) (lf 1035953267681312868) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 9298239979323086733370) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 6936768482219049484300) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 1153024870511509552) (lf 3244303) (lf 3244303))) (node (node (lf 122608365592731) (lf 1144001175227056158) (lf 122608365592731) (lf 122608365592731)) (node (lf 14161633475) (lf 9298240003512342544486) (lf 14161633475) (lf 14161633475)) (node (lf 614443) (lf 936853185627668494) (lf 614443) (lf 614443)) (node (lf 3260741) (lf 8117459209618201296958) (lf 3260741) (lf 3260741))) (node (node (lf 7046897705) (lf 9298185929530488422446) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 1022438072430329888) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419347177) (lf 990906277297881110) (lf 141303419347177) (lf 141303419347177)) (lf 3424627)))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 1532075) (lf 1026922976333217844) (lf 1532075) (lf 1532075)) (node (lf 132505178579145) (lf 1022421580158320678) (lf 132505178579145) (lf 132505178579145)) (node (lf 974899) (lf 936849887898042394) (lf 974899) (lf 974899))) (node (node (lf 81605370651179753903570950) (lf 918836587625283642) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959857203) (lf 1080983764853276726) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388745191374874) (lf 124809469542470) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1139548160517701820) (lf 8560118002699601379364) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14832378011) (lf 8486285987109820284958) (lf 14832378011) (lf 14832378011)) (node (lf 4228243487) (lf 8855473095452583051340) (lf 4228243487) (lf 4228243487)) (node (lf 57731273252903) (lf 1153042460281896972) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 7010609525898806263864) (lf 3309861) (lf 3309861))) (node (node (lf 2617548835) (lf 1026916379263402030) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1044959917515800588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 999883789738131478) (lf 7584194637) (lf 7584194637)) (node (lf 3473751) (lf 999920076843614278) (lf 3473751) (lf 3473751)))) (node (node (node (lf 139271) (lf 981871589245796382) (lf 139271) (lf 139271)) (node (lf 846773498378748044) (lf 139646433083444) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14430134467) (lf 1044959919931719728) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 999890387479085088) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288604689) (lf 1035940073541779532) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 8412634134196832010298) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389369947) (lf 140752723837016) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099733975230) (lf 7010609516003201613862) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 918821190502891550) (lf 1302559) (lf 1302559)) (node (lf 140200551768223) (lf 1135039055815114830) (lf 140200551768223) (lf 140200551768223)) (node (lf 62129454227529) (lf 7305604285601620901902) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375413) (lf 122059750834232) (lf 3375413) (lf 3375413))) (node (node (lf 125355601207458) (lf 8043618181331607306286) (lf 125355601207458) (lf 125355601207458)) (node (lf 13490512069) (lf 140747018625038) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 936838892513165334) (lf 8523751535) (lf 8523751535)) (lf 3473761))) (node (node (node (lf 1138699) (lf 963865983540641799) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 1144046255204073524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426780905495) (lf 1022421581634715708) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001657) (lf 999900283083882528) (lf 17249001657) (lf 17249001657))) (node (node (lf 47832447049751) (lf 1080981565829988357) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576050203) (lf 8412697184591615311930) (lf 34638576050203) (lf 34638576050203)) (node (lf 139652943790294) (lf 6789077436038792790028) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211529) (lf 7010591507102250238000) (lf 3211529) (lf 3211529))) (node (node (lf 105014166282395) (lf 9297996769550045495326) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825606689) (lf 8855473103149164445786) (lf 3825606689) (lf 3825606689)) (node (lf 16175145129) (lf 7010555459613533536270) (lf 16175145129) (lf 16175145129)) (node (lf 3506491) (lf 972891881338503228) (lf 3506491) (lf 3506491))) (node (node (lf 1035923583082487942) (lf 1080959575597367342) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980235) (lf 1022407286104293408) (lf 13758980235) (lf 13758980235)) (node (lf 1974385) (lf 936849887629606934) (lf 1974385) (lf 1974385)) (lf 3391851))) (node (node (node (lf 1155085) (lf 125351036878855) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1144026463994478646) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 1022424880303865918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007675) (lf 936857584882204704) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707987) (lf 1135033558995271782) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548349) (lf 981896874993238092) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 1153018271025725452) (lf 1892579) (lf 1892579)) (node (lf 3227927) (lf 1153025970023153712) (lf 3227927) (lf 3227927))) (node (node (lf 122608365592719) (lf 8855419026968287068190) (lf 122608365592719) (lf 122608365592719)) (node (lf 97926681079912863791333380) (lf 1022395190134030348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056429) (lf 1153029266276384782) (lf 2056429) (lf 2056429)) (node (lf 3211591) (lf 1044949475510779966) (lf 3211591) (lf 3211591))) (node (node (lf 15637749927) (lf 9298239972726016966702) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 140754333990944) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419314385) (lf 1153040261929697302) (lf 141303419314385) (lf 141303419314385)) (lf 3252619)))) (node (node (node (node (lf 106501) (lf 783713205641134110) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 1144016568389681204) (lf 11745452171) (lf 11745452171)) (node (lf 131955422757008) (lf 124808529756198) (lf 131955422757008) (lf 131955422757008)) (node (lf 111830139851395718072385586) (lf 936853186432974874) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 96217938911371) (lf 1026922978682372154) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638579237) (lf 1080989262411497526) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610379350227) (lf 124809066971224) (lf 122610379350227) (lf 122610379350227)) (node (lf 1720444884832141374) (lf 936856485638996004) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14832328845) (lf 86865042898974) (lf 14832328845) (lf 14832328845)) (node (lf 34638576148511) (lf 9372026965513663807564) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608413863) (lf 6493929531958414721038) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260711) (lf 1153024871048380472) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 1144009971319865390) (lf 12013838499) (lf 12013838499)) (node (lf 963880284776317062) (lf 1022407284896333838) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175177957) (lf 6493974572352735019030) (lf 16175177957) (lf 16175177957)) (node (lf 3277145) (lf 122060287901784) (lf 3277145) (lf 3277145)))) (node (node (node (lf 335889) (lf 1080950779503951879) (lf 335889) (lf 335889)) (node (lf 1062952877562298508) (lf 1144031961552699444) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1810643) (lf 846777891659677752) (lf 1810643) (lf 1810643)) (node (lf 8523800631) (lf 6936768493214165762080) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940559) (lf 1135019265344110668) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730988573316399126) (lf 9371864826031473524794) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353243) (lf 140752253116508) (lf 16980353243) (lf 16980353243)) (node (lf 17249067249) (lf 936853187238281254) (lf 17249067249) (lf 17249067249))) (node (node (lf 18144022421519) (lf 1026907583170396190) (lf 18144022421519) (lf 18144022421519)) (node (lf 1144019321196232862) (lf 9298140915524447191126) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 132506789404901) (lf 6493974567954688507918) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522869) (lf 1153042463234687032) (lf 3522869) (lf 3522869))) (node (node (lf 56628540203047) (lf 9297996778346138517550) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 1022405086409916438) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 8117315072439892623382) (lf 7449927759) (lf 7449927759)) (lf 3391845))) (node (node (node (lf 5033271307) (lf 1035923580867362862) (lf 5033271307) (lf 5033271307)) (node (lf 105015240155279) (lf 981886979388424246) (lf 105015240155279) (lf 105015240155279)) (node (lf 122610110881991) (lf 1130512370738184252) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248886969) (lf 7305757417884556427296) (lf 17248886969) (lf 17248886969))) (node (node (lf 84023517546408279848181766) (lf 1144031962157006934) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 94905178124558541550600218) (lf 9371927876426256826426) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139652943757470) (lf 6789122472035066576908) (lf 139652943757470) (lf 139652943757470)) (node (lf 3326217) (lf 999900284157624368) (lf 3326217) (lf 3326217))) (node (node (lf 122606352326807) (lf 8043699237328807100446) (lf 122606352326807) (lf 122606352326807)) (node (lf 1441185969377509408) (lf 9372026973210245202010) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1007725) (lf 936849887092736014) (lf 1007725) (lf 1007725)) (node (lf 3408193) (lf 140751448539196) (lf 3408193) (lf 3408193))) (node (node (lf 3288670247) (lf 8855401021365870575662) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 846764697520144416) (lf 1679437) (lf 1679437)) (node (lf 1657386792662138928) (lf 936852086652895254) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3408241))) (node (node (node (lf 1207006482650996740) (lf 138547525812276) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 7583703057) (lf 126450682937398) (lf 7583703057) (lf 7583703057)) (node (lf 9076798001593970114710) (lf 1044959920871243838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 990906277968969760) (lf 2056379) (lf 2056379))) (node (node (lf 10671579275) (lf 1135039056553410672) (lf 10671579275) (lf 10671579275)) (node (lf 8389107765) (lf 8043744298613848326220) (lf 8389107765) (lf 8389107765)) (node (lf 64328745951333) (lf 999900281741705228) (lf 64328745951333) (lf 64328745951333)) (node (lf 3162395) (lf 1153029268558086192) (lf 3162395) (lf 3162395))) (node (node (lf 8191210140627843104910) (lf 8855464062964560855070) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311491) (lf 1022407284762116108) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056431) (lf 990906276761010190) (lf 2056431) (lf 2056431)) (node (lf 3375437) (lf 999920076306743358) (lf 3375437) (lf 3375437))) (node (node (lf 12416589993) (lf 5234933812) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 846766896543399972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818464107210014928) (lf 6125039693076896153626) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p35519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13bc33e8b530cde18ac31083d10d4620543f2878d0f921034872838d08f62d12895c8f10c4209dc0ff912b0bf6032c33283c500a944ae160867b16da19fc572830f0cfa2d4c2bf85ff0a862d942de86a122533f2c1ac51278cf62db433f8ae5061e320a892c28722471734138512185be444c24e511fa1d212bc2c78439223b086488dc215003944661b683670895445e0648192a22b04047e3c3011f8d429633d85d32149444e3ac87670f59444633d864d0b9e1ad2887c677064242ea886c4e7200340043d150e78c8a439a885c67d097e1a42884c20d03553f5633c8fd48d4319d43505107818e064a3cac7f90f293ede2188fb6a20b1eec3c7510383fe44060658054a1ff1d9c3ac50fd8e8a43ee3f287c8a0ab19dc1909054901b19dc14c831f05b51a8618786a08d3b20343a786730d3a185c16d50f9a00a1ffa879c67706124152807c677061a03d487982dd0ade403a87bc427092943d633b80f5093143ce1868fcca1e3200c3d950ef8ffe1e1e4078786a0c313bc83050ed8c7616f434d50eb817a028a874c5850c5a12ba873c0d7057d43961ca8518a1171ee484550e387860152870c3d5086212f42574fbf8cfe3ef41798fbf0536424a37fc7fb0dfd1b6e36d80469f7b19fc2c6822104463ef23a6c7af0e99437e2d185fea19316dc86447d98b6e1a6a2b8c7d90ae143762e586b2a1b7173413650d98c9e1aca86bc6710c7a1a7a848c67f0c620a6c84884b0a1ab19fc255863105e91b363668800a0eb19d41e7859d20e91b4e36987ff0d0d434e10e858ea1a30e241fe50c98cea1ee4864908aa19f19fc10e83330ba60bb431386b8a19716c486550cd842e0c04865c08b047943263d1869b0da6182c3ff8684a18f203c3d1508b8cea126424b85672115431633986a0a187062c27350c18b861a8285fc80110061d7a85ec0d71bcd42ee31f869e8f7319c440688110da61b343ff87a521751b3e36787b8a177126424b85610c1e1a1285cc5b7216f18fc34d50b588660072859c67f066a1ae2858c67f021a421a857c7a30da611f63ee85dc88ef11f43128476a15b1714339863f06561a72855c6730d0a42a639790a78ce618ec2de869c8a3b13bc28e50a586661ad2851c1f703e2143a850c4f709f6074a3eac6d30faa15c284fc5710ffe203c3ea47ab8d9e1eaa84ec59d0972426e33990970d0a42663ff86d30f4620347f7509787a2170c339860b0c1e1a6c20f8494a12b200c3d2509387b642461ec801c87a70f5c1e9801c883f107c3d2508f80e60dbc00e508da0ca204a845c6150d35422627c84fb0039421e21a84d10961421631e869aa107201c3c1c7e50f054206085801ca0ff176c83ec80110061f7a83dcfc90fb941e6217847aa0ef16c4819507590221b343d2880d0da61ffc25c86850c1e1252839c5b720e319cc34e504b8cfe412a837c1a303b141b610e8270a0d713d42d59032a0d3022c11d472fa08e2032368c6d10e5d419e1a882ba8e531ca4832c7f90f8d418e10482528faf1f5c2b85061872a147282fc7c90fca1e5a82ec23f20b7030c14850598ae21ea43f287d8a0af022c11f505585320b6a829c56f08211a6e339869aa09f12541f5904f0f454146406904f901e1dfa826c20904f6094a825c10105e941263d19047901e1ffa395c7e50e5541160e885d103a9410e01981d10ba2406a36dc7db0db541061b383a0a07f07c40cd81b6a07b10d4255503ba07638f40f78e4aa07707ac0f68e58a04f147c1de9026a07300d481c5037a066163c33e810e9cf307cc0f882389ceb40dc7414e719ce239e41d58e749ce30ebc1d98e70a0730dac1cf5037876639ca81acfb9074a0edc1dc83fca06719fc10b858ea047084c81150278066409a818c03303ea0152817c3390ba60cf2816c4a70b1d40ae10985b120530f542c7502783aa006c1d1502587721082811c5d104dd408601a83bd00a9407e33f833ca03b13dc33d864d0c651c463fe8710a03707c4019819b03a9406606180c51c89405e01981f303ad1dd63fd87748ea31d444018706a02b19c43a787570da61b3c3ff87ab092e126430785610d19404e19190118126053a807c61d09354036339863f065a1a8a805c3c700a940263ff86d30e9e1fac16d856d0c3d15762ae85630c3e0b6c803c7ef0ff21d4a802c80f0e9d400e33982990c7e0b8c7ee869c9fd33fa42715001901e1ec220fc6cd1021106e20d8051083d3ffe1e683ea9f773eec2584ffd85860d6a7e9c6791fa53fee2d78679060a3f4a7fcc17d04be05ea7fbc4e307ce12041b9844a9feb13d42864ff38dee1fdc3774ff18cfa0f542574fef8ce6170c1e8869b0c2a12523b2c6d10ec93fb61e086649fd703d41714fe99f921ec27f3c0d702993f0e33c8fc29fcb1a2c2b182da9fc713d41c485129fc319fc10b82f29fbf19cc7ef4fd98ce63f6436987ff1fa21d4436688111fbf1a7c350860b0ab61a1a7e8c2dd0c223f427eec8111fb7200c3a84fd98ce61d3c40682dd0c2e1a7a7ebc29705b53f5626586909fa7132c34b4fd185be158c3434fcf8ce61e8c3d286d30d9a1ffc40886850ab61a6a3ebc8030fad3f3633a80f505bd3f2e3ae8fc9901e20327e3c21705e13f1633c84cb1f8716bc34b4fc18d9e205a7dfc4af0c620bca7dec4af1f7710e400e4fb986d60e9a7dbc4bf09513ed61e683950819) (ReplayFast.packedGroup 6 0x13d4287451189ea1442294c4f70a51149e27b85268a4b13dc292452389ee148a176c67f05d90bbe33f82ee85e319fc17842f38cfe0bca289c4f50a251a5e33c86968d2719e434946918cf21a428d6c02f2359468633891a0a33319c48cc50e18cfa438264ec59f193943a633e90e8a14300cc85046c58d8a003a8dbc06f0b1d46d61d184f906da18ca8d9c587044608843198437886e00728d8c5870b0a46be03a90889f83399c78f83571ddd1e3e2de851a8d4719cc2e184110d463f043c751ad817e46928d5c213017e0314137901b047546a61b583a0a34f188c33251a580de028a8d1c02f006609ba8d0c6750cee2b728cfc4f50a1e467633381fb2305466e2a68664a33319d43398b60a30f461c8cbc03508ed465627684ef16c9464e1e68410a3233d0c1ab8e8ca31f18ec31e8b48a31b35d41248ec49fdb18fc2e28673063206fc8b287490ece2064351450d9fda14328c5c64b091619a28c4c48b08ed461e325847708f20db41d051858c4e460e1668666a30310c4319517f8096004c0db517d891e1992369c6710da543c627785c10c8645f2400d0f1100145f60df851a8d3b19c434e517b8c6a1664343c6710d0d45d627b9174a2f3191c8a547438c8a035c3fc87430579429632390a49f973f2c1ad5177841243ca344c6710d113f5e1048fd6a2eb150c324913ea2e70f74112858ea2e3150c823c5c90c011a7634390470d391e363f2878ca2df062c1ad474f8946043a369c6d30e9d45b6405876506b142a633890a90d0d117622e8632a2d716342025169853a18ca8b3c12d0809459614a82c30575458e2c18604a2c31cac3aa5007a00e187a392c80f0e49457e0ee8c20a2b34564023515d808e456403f514b8b961ad289fc5c90a4944e626a90dc997340143ae47a38f46203c3d884e2993b13d464e47c78f8e1fe43c54c9d8a9a1432629c18b1d19309624584748f871f943e14c198b7a146236cc7f70db2011a310c62119613056023913903552fde3e087f910092f3612d81d28f331e64379c7fb0de51fb640187ed0c3d2e6625b909a8cdf114c46146219832155c8a585fb18a619bc31080548c57228417e887a8c4332e461e862b0c42162c2bf8031005e00cc01a8bcd177a30941378c9d08f61f26124845310b119be8a587c91832305462985fb0a5a02ac06280c9017e18d42cc84ed0cde30f465c8bf717322ef4077801f00b2009c89f8685100e1f943e185050a0607941d8915b808e01e48acc6e30dad44fe31a859909da19bc31584b308960dcc28187c10ff220141aa868698a717ec331913f0192314c8ac8c3ca27f198c2fd8557227e01528acc35717ed44fe2bf802f0b1600cc137803118a630f45e68bbd184a0ad4124884c982b305431086690cfa19ec89f4c15a2b230528a7d14f15e60c644df514f861e453a8acc67b0cfe4544579915786122aba8aac63b0c862aba89bc2970532282a897c2bd1993204c641c7f90e85305660c912f0a86155c8a58c150afe44bc30280bf0092306433185430aae452c641867b0b1615fc33f9137067a09bc0ea801b0742332433e867b0c5618840ba847b09ad305633d858b0afe0154818802f120e09bc60a51538c721fbe3fc87ef0c3d1ce640187388f3b1fdc3ce46eb8ff61baa89bc67b0cfe454a897cc190a86155c33d867f226e454489751538676320a8a8c30f062a299a60ac67b0cfe0cec47b8865111e0c6460a5137850e19ec33f8af313f20c2c5b88907226e2aba82fc64108b2417c28c514f861627e2371c7fd0dc544be641828706753336063805498331f248a586290c4215fc30085ff0cce07fc0658ccd00aa40c401a8525183223da666c0cb0c42199c0ff827700aa40c42bf86290c42149401a86350b32199c160867b0cde19fc60c88a111f20bec1878359217e1a1a60ccccd184a145c64e4c15837e30623e4d14b0c4215fc3e4912f0a9a18042ff866703fe032c02a9031182a19fc63a913385fe31be17d886a982b15fc31486210a4a00d433f88f71152305462fc2f910fd30566378c150a2e317a897d14b0afe44bc899914d83fe155c300514b8c4215fc2aa85ff22870f1433251338f92162c2bf91330c0a450c4788055018a08f28a1c67f18ea30f417d8355113e2fdc8a0c0c900a944ce3e4867f226631d417d889f226144ce4789130a25f1f24310866718ea314c1a891331879407e043823c99870bfc17d8a168f93450c310912f0cce15542ab901f0f922fdc6589141025a330a8a1c621225e199c6299143196145261ca88c6a28f122c26b51458dc61ff437a51438bf60d5c61e51418cfa12dc89e841909762c2289fc48b09ae332289ec8e100a944de0df867b0cfe0cec89b513b808e06b489cc7110dad44de0eb8c18a26b3f6c3a0512fa25e198c2aa8203203e44d4099857f0c0a18ac2c5844b025e08ec0db801b00260e2c20c8054a26b44bc899c5fb196144c61478054a25f15fc300912d83fe0b32389c7f70e2544ae4798054a03f18a42bf854d0c0208ac28747c98f9219ec5b6867f15ca0c3c641867b203d449e05f80548f9319bc33d8b6d0cfe2b941878621224e19a4333852d0a862d94597863b0b7a13bc35188150fca1f24872848b1689449e893867b16da19fc572830f05ee15fc89586010a5a150c3318b65165e44b40ba8cc8a25b19ec5b6863b0b7a)) (q (ReplayFast.packedGroup 6 0x14a42b985d12146482a917c5d10a4548b608484aea457066c287522988b206e41c6852aa44f0a5c17e9220a4470d9c1cf521d8976472c8ddd1bb1011131690484cf154a444432684f7243a2a7c2628aab0b3218d43fb922314e6106c912c4bb09823e92911c293060e438407982eb14ca488417e8a08a4431a1c87c82dca43b19342a0921d0cca487e2e7864d07760f24291521d8b9e19342a086670a4614940fa839f06da461480e521b885e112a90cc1391bd1482626e920909b148562178632a42707dc0e85209a4264852900d201073a482290ad2151549485e4048684a42b193433286690a960b32909caa50b9e193422f85230cc6462a905c1a303a148268d5838b0996112a8e2d09509292a965528a81241647149048a8d072a3e6c1dc8fa8a4230dd43ad8046a41f1e343fc520d87760ef4332520ba4162aac8e28051128646ac20d819303163a12905d1c5154a482454680e5091e482c55684db21da2044366920d14e612ec2ce91f30d1548362188383097a112a905c48f00a601444a1864722fa40840c9818b1d0f3a1c73d84531b65482690391c48a1b154428652078c9612340298051085e45f48109200870b16a41c28ff4a40b1fb440847238f561c8a901c06b01414806070847aa38f106c7d451c5a38e250c8e28aad154a43b440c8765102e1b3c160818b06360d6c17b91f315561a548fdc4b309cd47168fd91c4a3ff124426c51fba3f6471a8fec4cb1f4947ee327848b23f319948fbc203059947d634491f385fe28228f8c27104e6086c0ea51ef88b21e543d351ed864e1d648d451eb80d602a28c8d1911e2547a66f484531ef9479e3b58374a3cb10c425e8389089543462d490d0a3c701ac87551e180d6028a8efc5d323bb191c35951db890219b28ecc3d5097a12a28ebc4b5079e1f6a8eac4bd086212a28e9c4b522b9131626291d18b5e1a428e7c4f5042616ac2c751cd8426163a8e5c4bb2393167434250e58b5243928e3d18b238b2a945408a8d072a0e944a1818b1cf6445c7c851c3a0921a228c0c59d097246048248684a38302fc05351bf8f1a1ea28dec13b09cd46ee36784e2a35716b42668690a303109c25c915d879e125289cce2b027237f2890cd4f028234ba88fc2010ab144261e88494a1ef0f3c24c50e587123fd285dc59d097642aa82fc5990d191e2e3c5879508b1415e05e80a6a09f0d9c1d150358b5e3f52801c6c50d913fae00f915c9fcb19f488f4fd78cee44827e8c675209d3eee3388fe49f6b0a148d54c1989de417a2afc67d1f7515762af855c979b19c47e8450d89ea1432407c64121c9200e01a90348ffb19dc7f547fb8642400a3fcc5bf1f691e3e277878e8fef19f48c047f58cee3f5a3f9c4ef18311fc633d91388fd700cc5e647e583fe33323f1c02122111f6e33a90f68fa716c482b47d18ce642ea3dfc3c508390b7e33b82de8a0713b4281451989de14620d6c021035906be01081ae835700840d5437780460dda1bac02306e90de6011837880fb007c03e4079803e01e203dc01f00f501fe00f807e81bb00a406e40db8052036a06fc02901bd036601480d8812b009c04a4097804e025a04cc0270131070e01581c2838b00ac0e241c1805607020e4c02b03910dee011837a838f00ac0e34397805a0e5a34fc6730d3d146e277851a8f03200c3c047bb90061efa36ec80f0db9003e3ed800e8edf1f6c3b7471f8fb61c7a38ac7db0e291b9e3ed86e68e671f6c39946f18fb61bc23bcc7db0ef11db63fb87d08ecf1fdc3b6471d8fee1c7237bc7f70ded1d263b387488e7f1d9c39f470d8ece1c323c2c7bb0f091c2e3dd870a8ae31f942b847c18fca1f8a39dc7f90e751dce3fc87c08eb71d6c3b947a18eb61e823bec75b0ef91ebe3d787d28e6b1ebc39a47218f5e1c8238bc7af0e2d1b1e3fe86c68ed71ff43b547018ffa1c02362c7fb0d891c663fd87188c3f1fd430f47238fe6187a36fc7f10c3d1b763f5861e84231c8c10840478dbe011a36bc6dd008d1b5636b80468d931b54023400f8d92003a365c6cb001d1b1e363800e8eb31d643b3881920e146a619380f505ba187433982df0ade185c2b490710f4b204440187a50939430633990c085b719dc16d42e38cee0b8a16ec67705b90b8633b82e08d0b19c4342468d8ce21a32345c6710d15126633a8498893b19d424e44958cea125224bc675092d126e33a849a8a0b13b4282450789da141a284c4ed0a11469601a91a8a2f300bc8d2514b8cf645e289fc67b229543ae01790eaa19b13dc89f46798b624332310c6790c413f1e33f8fc6a22b19fc88a51258426449286ec67b21b9436633d90d8a0df00cc837504383e2410a822c0332089428e27a90a2a08300d482051b98b864212843c67d210d40f633e903ca04f07dc8135019818240620e8c03303a1074e01981d283ab00cc0ea41d9806607621d1c03507450e9e01a83a6874300d41d0439f806a0e7a1d2c03507493ee601a8fb88d6f19ec35b46b58cf61ad2359c67b0d651ae633d86b883af00cc0eb44ad8cfa12b2255c67d09550bd633f82f4896319f425844a98cfa12a2257c67d095d3ede33e8fb68d2b19e434a41a789f6069a1b8c4f906e1029601780a4815300bc054452b89ee14aa071c03101c5039601880e4814f00bc05340a1805e0282051c02f0145038601880e08a1f) (q (ReplayFast.packedGroup 6 0x17c42f2858ea6671df437e53318b9e1ae2997c6d70e6a0a02984c31906160c445345167a2ce191c8a18fa8835b00ac01081970a66070c38c870f0d9214dc0d65167a2ce3a340c7818b0bae477c7d4842108364c14789827b26114cb63ad86e8a657032c211532987f2108a993c0c50841002e06c800b03814c960659323878a1082990c0bf08414c7e1008666a63b1bb498dc6e300f14c6614881ff040219b28b3d1671f514c5e21884c1020612aa92cc4c324b14c561de83a4a62715cc2c08402a39b16c48e65167a4fa445c19b91dd0bae106c0648421077e4c142c085830ae6022c8b3823ca6234014987c75d06b544ee094823a8a670084299852f22754c36029930b809e10828a1c3c722854c26062930b2612016468c530b817e362a984c0c507be025437686e300fe346283fc59520fd4c1e1d786d8a60b032c210930380a60a42980cffd217e4bfe2ca863705fe1a1a97ec7c10ec54bee2bc858d04714be63248632887710ec31952f78b62101297ac3f708394bce0cf81b6a5e3122c1d152ef88ca038a976c19703591c6e371871aa5d71b8c37652e9819a03f406d86f70e054b9e03380b901454b96309861b25c741c4970cfdd05b54b7e10b8fe106020a6c11e823f25bb07e40db507fa0fe1a1296dc29505860aa2937c4b724dd4b6609f80e7012e033437786f701b54b5e5fb8502a5ab185c16d52d3819a036204bc061012d4b4638b86d6a59f1b5c3d7853c886f10dc23c52cd8c76429c84687f2a597189c3188478a09f0edc82752c9832e06aa963c637148142ae31a90aaa58b062c961d25521894b0610b82f0a57f02ec05352bb8b8a41c26a1c1451a854aa639d82aaa52f1c343c844c78996130426347bd86264a5a263c4c716ba04dc18184c703164aa43de876525754af60f486daa5770c4c7fe8a44a54f0a5c17c82dca51f1b6c94747998f32121a94bc0d70c8a4ada947c79f090d131e26584c6a4f7167434544c789664a3c93d84c715de4a5c87a44c7898e124409b84dc898f49ec0c5928f096604dc1818313098e03cc264841b09ce1edc3c692a706660874734812d05e14ae630a856709294ade161829505794ad610b830105d94ace40b88092563431434f855b0c161a12957c0f5061a4a92956c0d705794aae0c58fe6a55312cc86152a7966e27dc8e384c916394a9617d8bcca5471204919529d8f5a1eac87f881725394a8619687d0a53f15bc171529d864e431434f85690c2e0b8a94dc32f24d14a6617e87f4a4d3171486244c7896649a424c84c7252f0f4459b5295864608243fe526da4da0b82949c21304794a461098270a51b174c19986b8a4f71324947818b096649ec307924d251949a69348498a51f062c259910c9ffb0bfc7fe528da3961a24945c2ff14554a260fc8290a50f0f442e38414a50b173c29552838f62430a940c3cf21e949fe342872f0d3d46ce8d982f2a4fb191c35b527b896612542649268a4f319242955277871a1052939c2950c6e49ca93ad08d21e143f687e82baa4e713bc32187eea4e30c7c578526f8f721a7a936c56f093149ae2968524a4d30f441e78af8a4cf18dc34442558126171c12a52658dba1ffa921c1bf1d89471e04985c723253f162c6823c9f6f0f4404985c70821282614c82dc92871cfc30f44c583ea075a181ca09238e250c18184311f6e12fc255857907aa1a5c08a841b03163a02181c943098a2ab418d9265152e28248e3818b1f8a12d453985ad24861a5c181833d1c4204547364fc592861314556831b24ca28248e38f7f067a0c0c7e28f64898b1314504526589962822931c6cd0e0d49862b7849c9f2f37e42298f96a3eb0df42254a099556471c9308a09086212a41ea841b14e612ec7d14a0995562a5c4a184b724c628248fa5263831612dc9265261928612cc555818b099229cc50491cb249b4934404525f863643027f0c3011fc1493e2e190c1249e464a92ec5ab0a25496e0848fbea4b30f5491b51f3821249028e3d1c7155647cc92bc4b30b5e0c1434b51f3a3e62ab44a1831b03162a048609255a49a205a929c2e9067947ce8e38aab098b1aec26251c7a38e13144a1868123e61b0a928c21705d9493e0a184e6a4830f5426184aea3e719f444686a5249e12ec53983d5086243849208109020e29948448633052643840798a0923e60c34910524f831647cc926880914121a22926c6cf09cd492e40084e4a49316c404584069f8b0bdc7e252478f56205c34f51c7a38e1372922c5990c6a1a12921c5ad01ea299418184cd899a1a5a8e3c4c5238e1aec5555241899216442cc8a9f0712022c202523f80da02a28e3c4c50d5a471a904c2232169282631b8a08a38f250c0c58a97096e2a041e8910d093243d40798fc714c92a963249208898b2a9426291c723ab0f548ea4aa5952e2a942629239155a2a048e391ab155612dc84d8599153e48f62a090e4a4773edc2bc910aa47319342e786b2a46f16c404584029f9f3f3c24a85610ace1a14397869aa46b3f2424a85670d3548ce2968664a45714b41c68522a4131504904520b8f56125a904c5230a5215cc2e89207a14648ac0e852018862112a262caa50c922a042628aad241219f427b84df086a18cc90592331556481c2459200a4672a7c4a185990c6a0c6c8f990c124631cbc343520b8c921504332845f0a46) (ReplayFast.packedGroup 6 0x4e221bfc08b09ea0f547f284050b1e041c1bf911a99730c2c65c93f8a9330a1c9495497a1fe202c34450dd8c8e4372a4ac19100a9524e80282da870b153c1c2549187aa130c256548f8ab6158c971548d89aa4cc2a45c1ff00a911ce075836308a60de42398486a9131fb43a082baa8d30be4a3454878ed61f3aa42c3b907494cb61bd807fa65a01fa220c4410c65520e3288528a90305cc8e0547f805203ac36c52ed83c6140497653eb817a02949f591b6a8fb1924291547b817e51e60b691e08a17142c0db54778b4a180a001c0230ece1b640018374a8eb02f4901534788be4d1aa39c13b27d151c62b985830471402e05f80a480e70804805407180e601c42c7546f81961072a36c0bf083951ae2d1858ea8d30a5c9fc93cba7960aaaa33c59d079e12e41f3513585320afc89a82daa8cb193c89f50dd8d7e4372a31c5d3066e1ad2a30cfe12066517e0829088a8bb0f341f3545ba0fa1772a2cc4f909ee18b431184751fe70ee41d04273a80203347f9426b84e6160c135545789de16d43ea545590324312a29c8111fb62822a28c4ad095e10d426f41a78366069aa27d08906ce18cc14d801c88d311a40b484aea89b10d426784a8a89716549a94085810a086403a47fb84121feaa24c7b11f9246e2a23c4d30d6d5116371942aa887013c0c954418dde4fa23a6c2cb0e9a0362a1fc059287d3f8e2d48fe2a87f02b403d543d832e0702a1dc36307560dd2a1cc3bb00a950de1dc839ea86b1df4023543387f24ebaa18c5d70835090605f80a2846f08dc2bd82409fe73fcc06c542f88a6121a3bbc3970eee0de2a16c79f036d054e0a980e0a857016c03d542984060152a13c4c1284b10c425754238176064a3a6c74d0df550860fa82cc82ab02ec0aa91e0a83f04dc0c9541d8a9a167c300514b8d7e452aa0dc3bb073d5066973833127a540860fe9020a82b1b8c3b59414a82f10c4255484990920152a0ac3e306ea002403d5307805a4c1aa09c19f053950461f1807aa81f013c166540d878a032420e540b86d20e2aa04c3c508be0e7aa03c02d06c64842a02c2510129500e0a28249012950060a2809682d705ac90153ff885e11fa9fec0c100a94fee1e284228eef1dac3bb53f985f20c2c3fa42638c7e0c54161912920e1096612c82630b1d05a60b480e4a7ef114c06d53f588c2039236bc02b075e145c36b872103894af601080eb00520ed495e446988d203929f9c3a5074e014400c80a4a7e307740cb81aea7df108420e93ed8b4610129f5c06d04b20292911c3b72445402e065900aa7d3018404a4c2ba7d230ac1ab8c40a7d30d4c1aa8c26a7cf01ac84452d9815e4b629ebc58727ad4f96018908901fe03829f1c18b12414f860578baea7af08fc9ed823ca2bf0d4c6224c09a7ae457c60440a18172019c05053df81664f7602d8078a7b713d427d92dca7b3058c13a53d783d2078c5fc4c15832e30529eac0b3171d4f4e03380a4a7770eec9dd53d1815a1b6a9e7c6f301b14f3627a84fb27594f2e8028736a79314045f353c781ce036a3b7c76f0df12f26016802917914f16311862d09ee13e41d0847aa78713dc27d81d4993f32842708c9ea78313d427d81fd036d4efe0fe823aa77b109c24b53bb89ee13e422f83a2a7730efc1c553b7808e1d6c1bd53b5877e03141fb8422a76720447ed82dc97df2fbc625835718694ca60629328a76340fc13653af818a1072906c62324194eb60fd81b6a75718e428082a8a7532fd4628835718754e9e1438600a74b1eb487f82dca7470f1c2fd93a1819610829cfc107003911ae014846b1a5d14862b9857b04e111ae016802b1af63554235851f0a424bbc33251db83460a725ded03f0f3f16ac7fa446b805635540168d7b177a2ee43cf81d5034611ac071479f805a35ec3cf92ef1b091e7e0158d5503ea07dc8ed44738ede1e7a235c46b08e618ca9cecd5b06ae35929cdc1f503a94e660db903f03fa1492176c29b04420bb29cbc52b2426148a9cac5b1047d4e4e32b8632a72304242618fbea71f00c40178182a12318c4848455f8b1a0884111855ea71b109c24e538b81ae37e29c4c63f20e14e1e37887048c1318f42138608a70b48c434d5383884e4e0a304c4b71f9d181e30485730c0d203e277880e9f7b43a42c74d4182963502252c631093e12947de82f4a70712dc342904922111b7614a86450db946f61e885b90b2a12dc34288070ffe20243c690c70d9e10448de8498835b07a40d65381899e1ae29bfce451cd20d2c72a537d900e1f042ec509189620f6c848537b886a11d29bcc6cd0d0d4dde2d5823ca6eb0f3420653738a5a17629b8d0b1021a163417a536fa0e215a416d536d8ca2148a4a1d2db052a250a9b5c3c307154da61ca91b9102a4d9e3c6840ca6cb12dc88493638f562024345536181ea4a9a60cc395183132e665c8358a6bf0e2464e535d8a5a43929adc19b03a14826318933f24120bca9acc3d507b20e2a9abc7bb0fbd4d561e38420a6a718dc17e8686a6a341ec34d534f821243827d9c5171f654d3621a9240a69741ec2ec53498f961d2415f53478842150c1d253458cb218ca9a1c25103814d062b985810801101e93c855887ff101c2bc83fea67f0a6c11082f2a67b145c0e1533b83664ce62d5850ea66f1bcc38c80d9038204dc12180a0a66b15ec2c684028bcb)))) (q (q (ReplayFast.packedGroup 6 0x170c83855bd8b8a56f2ab4c299064255a2adfc21304dd11d632885d10a490e6e328839b08e956f62e189d8ab7717242934545a446149a291c5450ca217241cd85228ff717143fd55b9871a10329bbc21726ed56de0498d72ab6b523c9185581841256029b6c5d126d956ce1b9945cab631724328853f0a4556be2d28600ab030b6c87c868c86ff56041bf511b8b6e446a285c2150a1556b62619562ab57165434255a989da499492255a7806200bc0bc55a5a55220128a6c1fb28e24532ad1c1bf0ea6568664182baab3f0f34915c5d9245610328f8c04f013a47c2a5fd4bf0f2d56768e4872f2371401e1e3841c8ffb07dc0eb456b8ade15ac80387fca6e30434268909126e1566e259955eab330c7c14c80f529e5565e14b82aca5c70c942e2820925c556562c68270ab27023413a5591a7021604a26558f8b8e0f343ea551587a2545235bc4d90d6d56362c1823cab17167c7fa55898b4a08eaac3c7ff2b0b3f24802936eab07169411e55818b06432aabfc325257555f626194a68feb0bf43fa557b852e49949a955798b2615c229ac3230a6955de0848fe0aaeb067c319454f8b56084c2e682870c0a180411e854f275d557e0819570a05f40bc86c81032abd55ce1878fd8aabf1604258502faabe40bc86c46bd8b421af4348557189a240f2258c435099e12c29c0c64f270155be18c92baaadb39046e3813f1aad55ae31386b8aacb19ccab25569a91e524aa85d0e92a1612baab3c67d0b9a40aa20fc41f221115b63a9856caacb159430f87ef21fe15b6409936e8acb15b42b25497883240c23fad4970fe9434e2e690d2a72b17349ca5563811604d2a7fc4ef07a253faab0c67b0ba6434aaafc64f099e1ada981c0512605557633d85d32055556e26a86b6aab3040426c50d9899e4362a6dc4d3066a0434a6d5361861a4d82aabc4d32aab040ca48550b8872542c2c755539ae2379409f8e6aaaa30a1caa7c213219555360bc86ad02f5552e10b87d2aa93173c29154d584f65352a9bc64f0ba654daaa3c7c10f6d551626a86b8aa8709ecaa1553789aa54daaa1c5bb0bb955060c5831306bd54fe3278474aa7b062c189835aaa770cd488a55398ba654de19b86b8aa6b09ec2dd90aeaa67084c94894c725ce54c60cd823a9f7b19f4084821d1f7954be03b8134aa5b1a24a95c73f101554a62e68340a01304041a050038726400a2aec2fb0ce20c2414c86450aba40243435527a00a549a9b9d3730cd5549e2b6861b05b554962d8808b2a474b6c1ac81a904ee08eaa90c52d058219aa4bdc97b06262a6a956c6452559547e29683731fe9547619882f0aa3706a496d55198c4e19aaa8bc5a90a1d1cce14087330df154562e38570aa270b0c1554a7f8b7229faa88c033006a14aa38fc58d047507060e0871f0df1543e18b8254aa1b14b4335472989de1ca2365c7210d95444e88992a6a2d3006c8b4550b843e086c00e5509a1f6203aa83c3091411541600786f8aa0713bc2df8570aa0310d431954ff8b7e1f5216fc49b0ade0b7aa7ec5b90bb153ee10290f2a9f30cf4a6347298c821fba28dc2530e52146a935c7550e561f0412985db037249aaa7bc7170d9553d62e7864d0a4953ce33b87a70f5a1fbc87f856d05c553c62bc858d047d53be9888a08a9db165c2c98b12a9d70d541a38e6aa053168c81454e98ca24332a73c119047d0da61b483dca9cb2aac13d89aca9c7262413d891aa9c30f4424e54df8b721772a6ec333043a0bc22afc55f21220bcaa6dc2f50b06163435c8625096153664c38945037e246aa6bc64b08f13b5e78b8ed706aa394239cd2db0e720d62a6ac5bb0bb5534e2a094d18c92149239cc7390ebd533e01a839d003953360fa81d2a997160425854c98a5e2dc20c0c031005e060286ad0d50b1a12b2a63c26d21d609d2a62c0e108fd530e48e8311128d53062af909105e952fe87d851ca97b087419882f4a9770c6c34f54b9863643128e2d085084e471440854b78faa1f72a5ac5a50c0952ce1048299037e0aec12994b18e561d12a57c63f1f924014838856921e5185e8bd87ff200a3f2431a859924420b7c30b94ad8ad241c2a55c5990c6a1412a54d4a9273e12b41ed801ca95310e41ec84a8a94f0f5404592f6a94b0f5483b480d8d0e43e440654a38b4a528610b8238a93f0bec104917b21f243caa49c2fb0d0e1ffc802830f0c7e43cc2b49230a91b173410982870b4a09b481f8238a8331ffc2b49492a82b085c2d28e78a72b084c2d2858e9faf03d4862869f0ad2159c30a8fd6a5bb0ef41cf52998b624e5496e823ca46348c48384535a6a643e494c45338a6a14ca8d9c67f2365446e2ca911aa80f0eaca03474d81d21d3236bc1e30dad4be627b92f8a36b00d48da4fd1879e3f423acc63f0eb132e617c8cb888e70eb42394273828a09caa01c0b328294da60309402a5cb170c9b445658aca4b929c4c5b7271145060189140a7ef03ac9fb514d8b4a453299ec1e326794f5e326948c8a1707f4285408587ae02129e9c0b928314b260ee92c8a6b715d49eb480f8b7e203a3c7c63b0f1d1fce31d87f28fe3193c3f847eb83e61faa998c1f126b511ae013846aa0ab02e49e945ad8c9a4cc2266c5ad099918862bb8620a087066c8215041876e41023acc3210eb24152a4ec2f904f632e2a4dc2ff04f645b497f511ba462) (ReplayFast.packedGroup 6 0x19f4a8056758c3a183c2b4855b0da60b6aadac61d0c2a183c17d9419861e523cada94190d0d4bf697e835cace739e40eb4c158056305294ac6772529437e2e590dea997532c35c560386b60d640ef9602ace342fca9e5277a4ee14aab37c13906b559b621380f5093959ae2d89068a52b03d41e8962b0eaa1ea494a96698c3a1272735ce6b2ccf3a2c3568e88a72f17249cb54998b4a5262b32c6cf031613a2a37c5ff28de1802400c80109cd598e77f85011d2559861c6954890032004922565f9f9242b2b2ec34522f548d68639234829f03d40a7565b85f645eab2cc3150fa1595e18792d4aca7171418c90c4ac9f1714b24c72f21894b56862869f0ad24b52b18c4d32a7158ae1049514a9e753cc24e529b902a4a6a3a5c10324811c5638a874aa97f52fc22d4617861e185aafcc5b721895426297880ea83b1b3c86152afac6a4722937c52f2bd9497e2c982fb2c6a45ea90bd5090f51440e29794fc95db18fcab44aeb90124aba2f9c5f30b1d2b86afc87b695b30f44b294ab98b7216ec4ed4a638b96191c8814a1987760e8a4ddc27b2bcd254e325866a899b13347fd964f15d513362668ab91376254c0c58a6315b213047fd8aeb0b3a12ec8e58a190222046cb248e629433298c5768ad8899b133490b48a18d9e13a2266c38915c222845318ad921c20df49cf83731376254c0c58a190222046408d84cd15d6166417f917b100e1f0c730850907ea06a410a823ea42f298cabe8ad8a03f0df4abe4ff78b6e4d2c3ec4aed90121b3c4038783086212bc1e58ff695d3049c2254a6395d22bb45318ab9096a26ec4a9818b0636407c2735075896a41d4959869f0f5618548e9501f8f661ec484a8fc923a6185434f4ae994c62ae425a89bb12a6407c35d86bf15d6497c574501fa03e2ba49378a63157212d44dd89530316139c3d986cd2c56485a937ca631572407c57484b51376254c2d78aeb24bf062c926962aa37b18dc8de501f8c8e298c55c88a10b96440c570901f15d616845318ab91142191c2e5910315c2407c90bcfd515d5440e2cf854d283a14342ff91030ccd407e2ce89bb12a6062c25a8635249a1a1279fc5a5203d2b1624584d880e301c40874a6394c612dcb184a63958a3cfc4dd89530316298c18986bb15d6595c40587651ffa2862562caed1e7e26ec4a9818b0992124456284dd24be3a2440886cd2cae2bac09284cc9e7f26ec4a9818b09923a2c53181931432013c16182cd1e7d422e3dc908b24de43143d5860b0ab6485a035c06b021d595e264924515c243941c4964f0d0a1654574808b0bee0ffab2acd8b027e37f2b29c5c3238959462d086c12215592e2cb94fcac4f1aecb214acf8c7a1f624ddcffb15d6592cb288ab90b3a26ec3ff964f0d0926ee4dd8aed2c4e2b3c7e491b91589594657589bb15da589c567963915b21824b27c6371431593621881031fe1592e25d84b715722b64b1cc10321c126ee575864713762ba435f90dd2c9616442cc8ae12c6f15348cf49bb8b2a592cb1b83372c7226eab1bc5950c8e1ae42e996371375592eb138acf09a62b1456c842726ca592617f8a18ac4f589cb18cffb15d558be2d086c10d21589e5629649157258bc57696272c621ffc8638fc91fde2b6421a84d123b158c624592452c962b8484b91e515b1589eb1884b72c4d592e922868515c216549af8ae8ac935924576962f89aa4374b175649958a4274ae58ad8ac8f12dc92256458d82590e2d08fd4ac83069414e563f8d9a1a2a9a0d31308864d02b1ec42f091611e2b1dc2c3293558bea9b89bb15d21354b178aeb2c731654b1bd62b2c6b201c3e09542ac67183c3425631896612dcab88ad8ac5f2ba4b16c6bb22cd58ae97f8a18ac53135486e562782062b62b12c6470d71588e3c68414982b077460a400b8dee1c74005562180b20252b0fc3012a3958761a78f268e4719d48eb84270e45586e007870501f5547610e81012a3958662d8821706021f4c045838903660f4c2025009a56a40247f05617884e4422b0ac52d17ef52ac5fb9244ac270ec4a3356118f821d52b04c2fb2c11583e1e78570ac1b16847e9560b884e1572b04cfdb0d9a43cc2b186869faf0c9c7eb514d851a4532a7fc67529fd434e33f90d2a05719f481550298cfa40a29b4c0b126d1581e31e95c0aab7193caad54ed8b2a53b2b02c19f2759513e01a944eac07063c9975601879e12d41f555ff8b461802afec4e106b557ee4f089f5072a2762afcc78d238d568e14c95a322ed57de8828756aa931934aa4437f8cfa130c1bf55f5a43a2c52af9c7c129f957c63d984e2abdf43e48bb55ed8b6a1762af5d1050e59576e03095daabd3082416d55e78b2e537aad6c1032b595796641856cabc72fdc34255e1850e51daaefc2f9055157761b3838aa53f3f6c84a929ea7b305949ec53a78b4a17349d355db828a4ba2aecc61923a5575e2cb85dcabab16dc2ec551f8cfa13dc2e8902aaa0b06f4a8254a78712529a8b5d16b219553de2609416a4ff12dc93f53f1804253dc9f843e98bb2547c1f4529fa53e1272ae9c5810809574633b85c5041215c2ae7c0f32ac5107e20f95c0ab9b25e406b8b3eab971304aaf51a9876a1b627ebd1a91fba3f5aae4d071214e170c59a55c784261734143826cab8b43fc40c87570f56109c83885670939570e2e6826eab83)) (q (ReplayFast.packedGroup 6 0x450c7da90311846145c1d08c9a8217042c84454e78b0e18bc2ba94e705e55ade2c3862f2d6d5b161238c3a923b26bc189891ca103161c31784fb09f226bc43383091382420417a56c385f22bcab60c2ff05f6287aa30c57d0b0a18bc2ba8a1f11025182b5fc0c90c095af612481509863161c2ba8bfb825e08ea5d4c1e703d62fea5d2cb9d174a0d4c5d44c0dad760d5c618851718195aee6078517188d5ac61fb838aad5f301c2808c86ad472fe42808c1aabeb13d4b5753bb8b3a12ec345512b8c4614b433584f52d461204afa912b032613dc27a8b6709022fc427493bb0f662fa4366851723962f6458a81f101165ac2afac4192be95ae620180c3291545b68b6917aad6f517c17953c9a7922f5ab5ac123022246c2b59c4b516c15ac62c3857504760a1c14690a0a99353245b656ad89ea13dcb5656af896612dcb528b54a04312dc25d8b1096b712dc5ad440783fa40841e48406ad4b13ec27c96a4a7eb05cc9fa56ad949e14bc52955e3abc6140ab55c29705fa0aa2b54c15d03255a9e27a84f70e2b0144027855885970b2c38a92c8ad4b4e7c87456a38316260ab50c11b025e46c2b4fcc2b17c22f741a88bdaad1731cc628835317e95976099844aac9b19a41e4911ea893188c27a84f703ee30b633483c90ab12f8e6218c2d06ae2f8a893c3c5224d48ee2ca909a8d1b5694346518989161992899c2fb0d15440e3fc87c7101d37f62aa855700a911fe2d08049009a11fc4548dfd1156437421086bb1f5137f623f88a90b421204899889b2206225c6fe8655231137f601a80311bfa3e6c91d8455113a474c25a87a2a3131684024803500660134360865d084614a42668f8f072a2262881d13308fe22a48d5865d21ca227c8818898a267168401a8031231111fe2d08035006244cc44e9449086a192c23f5449a2662274b2688ab0b42120444d91d5112e12ec44c944909c559362d08049006a0134b4e90dd099a226421094831136536e1ca8f8ea907193c21a94daa267226425b85a10902138c1e8803500621ecc3d890951f9244243ed8fef084a226c455864f08fd3eae327842f29b53dde25b85a72be116862d088988f7743b426645a7a12a1b348e9860f2d1516862d084810b4e22a47bb860f0c16122c44d8fab09c61ed43d887951f9211648dc83950f753eae25d8fab112d169e2d08035006612042d3848b113644cc25986910cba195435d90e50a5222ac44b84cd228f0f34972513389c61ecc3d890951f92585c8dc889d11561aec8854f778b42120490e88971eee3eae2d48049009a12cc25b889d07aa4d7c1c4842107f93dde24091bb22661a223ddc8ab2d3a13322d0c049009a168421087bb11521b043dd88a9009a01242d091ab08391eee3dd8049009a1684210889f006645d47d584cc8f77227c2cc8635009201342d08421006a00bc018969d099a1afc245889b072a35ec6f69383113a134c417813f032639ea2d0c89f0b4222a47bb803322ea13347d586bf0c6a120490e889721be168c29687bb0f8a203c245889a8f77166431a87bb0d9a140c9228373096612dc1fe83d511393eae31a8481115643b490e8811112e1b3492284b3096e122c44e964d09bd3dde44f85a11152166433884ed006a00cc01788a70b723ddc4558fab099a1924294852b0a5a19742e894fd1b063e44766884f0fbe102412687d69f571664876852f2be620527bbc8a70b4222a444f859900960134b4e84cd0ab214bca7e8fab0fbe1ab433086cd1eee597479c45a1913e012c026914711565a7426686bb0b42229c2ac852f1f55168635d969d099a168435e85cb0bfe14b42df8481091612fc44d889d084e30628a3c89f2d3e440c8a3882f009200d4019865d0d82520c4538193099a062c2978e82a28f440c2689146a20700d4019889b237219743608655102a14a445387c1099a164c88151478d32451ab4fc699006a00cc025804d091646ac44d84d7112e442c1e685730b42101c29392e509995a762e7864d2a214bf613d92fd2a855a6e2a1947cad3354ac15656978c7e0c548b254db806200d423f54cb91960072a62c6272989481ea6985ab0a82481a843c103210d0f9608694db0c4e18c4a6543e187ca0f842b8569588c2038ab49c355069e3d3aa1cc2b50389419e01a94388f97171c14c83090c8a06fc83087c50f963f6c368874922ee419c83154b182123f1a12bd0e72962095ab48c4bb1f49564e0dc9592ad1f062cb3b54898cea4d9430c9514a6930b0ca44451da6921472b40c5c12d015a362e2869cad1712e48e455c587a2585c8df8414a95b109cae2929f05c62044a565689a14e42343c755a387720e8a89ac0d7226941863209060aaf31ab46f155278c86568a394c4ed2af10b6621386770e520b64a7f509f8cee1a1c40387ff2a4e58aa369c4ed0b32427c8bd42e18da60b82284c5090ee620148bd565fa7f25844a6a5493acbe1ffa970c63529251a7634e96890c224b82b44d0710c161a72b43c32127115a162ca8686a6df205c3ab82990c7e4dbab2bc7ab102e1eb487f9656ad0714ac292836b25b95a0618e9177037e4584129567f8536088417a4d679ace397409f8ddcacfb378409f8d6cacf7431c7e496798932125c2b3861520e141862df90609f9f109c31e8fceacef0c4c7fe549b8622526a923d247093142ae2cc90aaaa03) (q (ReplayFast.packedGroup 6 0x161c2ba913a8d27303429e88910aea0bdc3498c7f155d304e60683f70c46199c6068c170bf632b2606c4f70a7a2aa427a8aa3181a14b460982f71ff62abc2cc917b100e1f0461582770bf249945564c2b8b0e15d427a853d15463fec5578c0d0a5a304c17b917b100e1f0ca5581a917f5304e606853d182632f429684f7155213d4551863517ee06a44f882770bf22ab42da907e982714f42ba84b30d2e31445574c0d89ee14f455484f51546325c2978aad0d822abc6068c510a7a2244b5b853d155e13d455185990c6a1a1440486cf0c460fdc27b8aa90cd612042978aad14d20bec62b84eb06760a1c6154c0d8a7a13dc55484f51546325c2978aad0d822abc31183f70cd6120427c82f722f620243678c5109d639e480d822b18263032628c89118a139e629e84f7155213d45518c970a5e2ab473c85fd186139e629e84f51546188c1fb866b088e5aba64bc53d192e32f67fd8aae992f14f427a8aa30b3218d464b82f722f6201c3e1850306e616142ba8133025e32f45cb840507c629da64bc53d112231b463fc2fb2d6e29a2628c4b3096e5a9454d49f18b0e15d411c453d992e14f44f88c43850e305e1fb8be38c4613d427b964d0ccd2e9627b84fb03e607525adc2870d8527c65d2853d1ff6305c27a86c304ee0bdc14389f113f2267c161916c8a7b2e942be858709f613e464b91a30a7a2d6c73c833d17c609bc04f801c97c713dc52bd01b186114f61fb853d188615f464b8ba505ee188c2c284f50aea14b452b866b09022f8c527917b10121b3c27584b3096e3ef45244be394ae14f464b8be30662062c4994a57974a325c29e852d07ee188c2be85870aea13dc27c8a532d5a295c3358603078a30c480d826f04da0cf41d08161181a332a5f1c18507ee2f8a623cbbf028a2e72621cffb14b214f67fd8ba50a7a310c1808af298873fec6238c4b25e21b0c3118c4707ee325c29e866b0afa15d430183c50c6e0a542c38ba505ee13d427c82c3188631448bd88050e764b6c9d581a9188a41a41c54c5187ee13d457383312255312e1fb86230ccd311e29692f096b715f42c3826d17a631fa29ecba50a7a3f4a398c4c9083914f61fb82c318a20fdc1618c270a5a3fec5d285870afa325c8d182f7182e188c317862909ea15d427b84f90d8619ac2eb8603078a122c8da87310c6e14f4622844307165a94625808b16b608ec80d96ba8e630fdc62384f716e22d3c1ca8b3a8a7b0ecc0f682c3052a58243af835b016e0a04398876d0a7a45eca9593aaa5e32e947e9c2c307ee313c9e08c30992f325c73cc3011749325e60b83f70676310c161899e98270eec9784bd389ee13ec5e2c1f703a92e9660b8fd318ae2e941fb8c41192e5ada5d2d45f1cf22f141fb84f709f60cf409b816702ba05c45e9969f17c22e9403087eb015e304c04a86ef0e264f6c9648c009cf30fdc62085870aea13dc27d82b5182639e40ea545f87ee0b0c6204c97806200cc64b4fd389ea15d4a2f917f11023f4c48382fd29ce22aaa2fcffb28be296417c96b715e5517e17f9460a4cb16d42ed520dac2a180a8a1cffb16e1305e27b84fb048607648a1833b182e06fc1fb8c430586294a8a1c62f1fc213dc27d824303b20fdc8a18c0f182e0d04174815718260d4c5ec5143848613dcb65945e992f2f1415a8c129903190c2e0831d2965308e61196c51901307e213864524c91a3e02982cc87ef3fec34796d523ee13dc1fb8b71192e0efc1db8c1f1921332e9068be8992f1a3c27a84f90716132427a84f90d1e0e2c8fb83f7120e332c64b93cd0afa161c2ba91a7228617f4b514c9789ea13e422183c1192e0e2a665cb730d865b246654c978afa16142ba96cd2d72180a1fbd1f70afa15d41fb96d3192e19842ff4c978d1e0fdc1e08443192e5b548fb86230c5e18a427b96d0ada713d427c868f07ee0f041c58443192e5b548fb86230c5e18a427b96cd2da31b0c660848b236a5a945b38b5aad9b15f42ba84192916198430043f7a3ee0fdc8d356a383fe16142ba8403018601521fbc6c3225a0fda659c3af075a32ca1fbc4f5279a1a3c8fb857d0b0e15d427c8603077e0fdc1c555f5816a3faa60fcca90a2e307a906cbd90a2e2fca8a1c60307ef0fdc11d4c978d1e5b548fb86230afa18b42c384f509ee13e40268031005e00d447988f90716166431a8b670cc211ec46f88cf072a4e0c60e8c9711da5b2c26f90e1193705bc13a4b679936332a347d3cd2da20bdc5b391f7058215f427a85750d1e23cc55182cd149e07fc14a86010d822db4afa86372a5a0aaa347c2cd2d9a5b54b5196d72da6145c27b8aa923ee15d45b3857d03fe1804b6882f705821a3c9068b710966166431a914314a55b5e02984f709f20e82b6ac4f709f64e6ab69cc850a023012b68c5870aea4f3416681ff0471518617d94609937308c28b8c9aad9b47dc66586612d991a3e347920cad9b0b342c3857503f607fcb668238ad9f0f8c7f556cd8c5a5972b65c89111f206fc4334b67a79a2d9a8c0c63523015b2627a84f729912d9e5b386c30996483631686610895450e14a868c9817332c647850118152d9e8a184f709f607fc0ea91f709ea13e46658c8f1816308c2808b670a2e326c90683a0ad8f4f245f95143a3ee188c2be84f50aea13dc27c8ccb191e302c61d850116d62d9c13d8cad13e2) (ReplayFast.packedGroup 6 0x1c4434993e1045e318c3e7834918f51f3e12f90548e231a4c5d280af17622ecc5d680df0d262e0c5da822d173e1404020803f1742145c29d87cf0e224bb23d7c041007e1ebc29d4bcb8c7e0a64a564bb389ee13e47f94b83878e30220e0c1c101b11a4e3498b83176300bc0339088875b17dc21040df81be111c1d64ba9875e1b6a5c9c35318c505ae05e816a875b037c22483ac9717511436a479d817a51e22acc03121110eb63ce80df075a2e2c64f43ad976213e406f84f507860e2c3ce85850aea100c60483ad1866138461a43ad9762037c1e1857509ea13e41c5858508062f2c06f8bb1078613d427c838b278215d42c284030ab22e4c3ce8c0917060f7c27b93c51766413c1d68ba906ae31225d4c65f196d156660484f509ee076c5d481e503be15645fe949717f10eb65e48feb075a138464a4b9397261e725d8c0df181a2e2c5d88bcb80624f9407080e3236205cca2c4bb181be30341df84f509f20e2c5c5858709f62ec40468bcb22fe5a8494c4bcb8f3a13dc06f83bf278a413c5e58bb317922e2c5c980df17162fc43ce80af09ea13e41df838b07be13dc27d943f0dca1b640ed8c02976330343ce80df17160efc27b93c5209e2f2c5c98bb10f3a02cc00f84f701be0efc9e2904f179213d427c838b07be2e2c27d802f017e007402a805703b630aa5c1c0b701662e0a615cbb30daa1b8c03d8b93972213845c94bcb9966324c1da8c98976703bc0738bca97632ec42708bb2983b00b40158c1c981b327c3ce4bf18042007c5bf479d8f3a2f9e092812326b52ee60c9816319491e765dc8be701be2e745f584f909ea1e742238bed07860e2c1ef84f7171617dc820865f18122df42ac8be917ba2f6c0ed802d075a03c4afa479d97d61e742fe83bf26411e765c5879d0b0e15d411d479d97e62fac9e68bdd088e13d427c83bf07160f7c5c58b7d09ee2fb41da80f1181a2f3c870805b00fa1b943ce8487089a2fc48278be909b2114c0b98bbe97732f9c5dc8bf49847522c3334bb9977202ec0c98163198d2f9e06f8c2301be02345f380df171604949ad4c2782ca452a611c4f720822fa45f584f509f20efc1c583df17162df4a1f86e50f3a2e2c2238bed075a308c5df845301d6121a611c08d00624f948d84be78246049c5f34c1b82ba0382609c6230cd5302627a84f70bf6447a601c1d518112f9e2c284f50aea13e4201838b009a5ad25eac5d70ab12f4e7fd8b2a978f1ab426e4bab8b3218d48544b8b89ea13e41df96b082170c9408546ff8c6a1664af14169961e2af407a896281bf323406f816917161bfc5d5811d026246c40b980e0975705a431446ff82d21bfa5c5c6230c5a00c401a847a923b033406d41698916037e06f80e5178e05a448e90e9023604649ad491d991a037c26c46ff978e05a4314c62d089505a608e812717aa2f9c609862881bf32342c2858701be00c40af816902ea05cc8448be718ee01d4097834918b5037e5e386ff01be2f5237fcc8d181a03fc0b79089175631dc0198bd3183624742d0c2b71099037e646862d0b0e18bc07980df024604940b1816518b60bcc63b82d315d216848d840df826e2f9c06f812f18b618a464584e11912323c330915e81bf2f9c2c28575026e18a42028b8b19164f7c37284e1190e322464783c528da198406f8c448c530334099813118b62e2c02d93df0dca1b8438986ff01f60be41a98629188a306c9e692c91805305e2fe932a982704e409f8bd51756303601793e6974713dc27c95a297371b8c9ee4aa983e60974850407980b602d403c439183da4c1a0b5c25f02d5003699e8517001a0e5a0b3c5fd0841037e3148c1b0722007c07680b31756009c38e8077026e16142c3834d06a631dc62d822b1806065c06f8bc70062059c8d74629adaa2e94622839186ae30ba06fc6f70c4618bc31484f703c20ad40e286d901be0ea42268391236a321252bc3151341247627b84fb048609440ec8c1a8d2702bc05b8ba28a7b188ca24866687ef311c09c813b1735042e29e830707ee13dc27d8aa90d26247452b810b03aa2e94027819318625a7a085c53d060e15f42c38aa90d26247413a8bd3021618bc27593e705e92f4e2be858716b700bc019827494af15f42c384f720364f6c13646938a7a042c5ad8aa9060e42047fd83f70afa161c27b8309143e2bcc17f82c318821a4c52b826c96b714f418385870c5e412a554c10b062214f24f8c48b0cd51a4e27a8ae71ff62bcc31a859909ee133413b828715e214bc2da85db20fa5a12275c31306122562085c6931ff613ac0858b5b135d1a4e275810b188626ba275c4f7155213d4551853d07ee1a4c5e98c0d0a5e2ab427586c1155d13ae2be8bd309ee13d455183f70a7a0c1c2c3810b135e09b480d862313e20bdc8bd88090d9e19ac2408c13184e0d342754c1387ee14f45e986230cd6120427a8aa309ee15f41838587021626bc136901b13e20bdc8bd88090d9e0d3c275cc5109d53036627834b186d2f4e29e83070afa161c5e9826d021626ba349c53d060e13dc27d869303b2308c4d7469387ee14f418386230afa161c1368bd30ccd042e448853d060e161c3179309062e0bd408589468a7b0fdc2ba8c0d0d26304c9d48c730a7a04b4348453d89ea14f45518aaf0d26304c6068c4b0a5a45ec40387c3295606a41fb8c732752))))) (q (q (q (ReplayFast.packedGroup 6 0x5948834c7f8d0a44141ca8c7e8d0b205c34f8817218a170c31f88172bf24ac43428a80a563205c40484b725611a1640b90c50d0a205c2e187d115051a16342962ea7ab19242a4917ca7a3187416e4685899612cc40b880927a2430434f90c50c16156c3428a82a7a3205c3e8509f8616427a9e4c6112d09427e17d909ea78f12dc9e0c2fb27814f161e384228d9700ac36581dca7831654b1a868aa75719d4b0753a9811653c491b53078c6e4c1a9d2c54d0bfd4dbe3238668a68f07ec166533d85f60c3c83888111fb61b347ddc6890c223eea990c56326a5107e18a841ea63f0c54853531d871a3092846c32b21194c1e01082fd2b2d4bc635d8694a5c30bfc17d8a0ea55f03340a380faa2b302d40ef915900f1075e0eb81d900a6006c1d0478b8c820e542df83d1084e1e2c206529d99ea3c141f18efaa11b06fc846526b8b9654a282fc63520bd4236830908d2c0d49960eb84c503ee19b292ac4ed0c720a543f64dbb9b821ab46dd524d8ac615a4b248684a41b5924b425101878a4402890d1210296050c6d951c981d203628dfc59d255d3226644933097e70a5c5f946d38ce21b4a8d8c631298930560108c14a35f19d4b1550a98c6a42a28d3c59925c1462631b96aa89d70c54275518386424dba8b6c5812d05457e18e952683bb0774a1e5153815e51ca1f2c33507c92ae62db8ab8a27702b4b10512b899e520a859c0172a650dfe2d4837ea15319c4ad450a1852e577a197c32f2b6d1fd631b87f4a11319d4a8a5081862a52ba83fc3c7268d41f60119406a0d3130ca53504f87920804666504b8d9a3f6c14b93530ac60b6a823d49323910ab67f181a905593f4e31e94189f7b03d494e90f49997136c65bc0350062192c2459078996758bc4204c8d991a32dc66584311f7a32cc7d14fbd906212ec7fd88469cf3137c8ea4d438286052c6d54ccb991a10c48ec8cb39966137a663d2591159323e0248c8e996f3234024819303163a0426f84351965323e64781931d0132ce01a803109163296325847a993f0f340478410992f114c7cf4c8d89ba323264ac143028234b2649c049032532360248ffb03263e8c7408c8d191f00bc0188d81027e37c2646c837096e211a645d1d7237e1fe2644d01b0a864e9a643c9490976255a642d1050fcd31fe2e183d10819151e2a3904698f746b405380a30842107403685cd28d52e2e00f8b8a98ef04e406d4c638b2616545504c5b86c60eac1bc4c25885e192c61245198a32315e3e3840c98a3062c92a95f8982f0f1460b4c4b816650aa624c5b90f821e34acf4c47879a16e42064c459ff61b0a621cffb13f131063259188986f169411e82370b0606a49064c35986639bc1a58e5a98670d5cb0e4c3187620dd2617c0eb01b5126e3ab90ff0f56202c24d8c2b8ac21a2a0cec237047a06740db4c23a18e40148074c1380aa522c98f4073819601cc6114c0d824a046c0bc4c098b3e15342874c03806201525fec5730b0608fa5fcc5730d692fce31b82fd2b012fc631b95aa97db191c8594be98286052c6cf4be184125a025edc6b50ae63f525ecc5bb24d52f5e0df9060979f0a5c9714bb385f60c945d94bb98c7a4e125dac5c92d352ece104968c976306fcb4b4baf852a2e225d2c7d90e5f1cbcad54ba3a00a3f2419392d4974320543e095d4973f18fc17d9568973b16dc2ed4b978c92150c8c14b958c92150c3324b918c6a472a5c6c5c327092e262769152970f12d488691d6970312ecb1f4b7f884e4d925bec5950d152dee0a28dae96f30c4c9804b77896e2d06926868a93db380c6a18da492fb03d43f5d3a5092d1f3e2d8823a8e230164056931d2c411a4e019802f0b1a160413a462d876e5772314c01f004e4f421fbc14927d10bd618d830d1381042e21e8632806f0104085803702462efa01bc10b0082048c5f580410216048c17a822d17ae04645e780cd0c5e161c09782f317c215d40988697006e037c1b984f717065b1c5d88b9d00c22ecc5f4836307ee2e945ec8ccb032e133417e93f087ef2f3c1fb84f509ee13ec4c08b6502f21fac66542f5821601040918bdb01622ec45ce410b8082037c1b9862d021602d431482f515d22f6a17ac6930c520bd45d180410156037c1b984f509ee2e0c3888ba50f9e2efc5f68bf319962fa42298b41279a4f223e7cb83234e064c0ff86230afa161c2fe82911ff64f64a9c86c28e231a4c5c1862918250bd6311862d05ea11ea314c6290d27042c0568baf00822fac0558bb88c5302ac06f83730b0a0f14314940d09924fba314c3c5021602d402080ab17b610842fe8bf48ab3037c1b9862885eb0ee49e2410b971e01045be812701be0dcc2c2862d0aea1014a06844a8083010405580df016602bc349871127aa2ddc5c18aa9172e2e045d98b8d06c6145c0858b7905ea2dec06681390ab20e5c99993c68ab32ecc5c680df06e616142298b91078a11149f742f5a8f62e52085c0b30e2202bc5bb802f27ce1c440598693015e2ddc5548b8127aa2e0c5cb8bb3171a145c2c3862f09ee2dec0858b8705e6133416987cf1711042e2ac871101661a4c0578b7715522e049ea8b83172e2ecc5c6851701be13d427b822b16fe14040858171031225f2085cb7b0c4615f42c3862f09ea13dc5c482f5027a13344be8173013e1ae408589ec8f9f097ca408b948e23) (ReplayFast.packedGroup 6 0xa40f380ed0dae02cc1d180df194214ce1f18d90874719ec31980b3005203b433d834d07461ab414e81950a66133476482b5035a2a7492f8aa68daf03b46858cdb19d64bb409c80cd056a4f3c38743a3874603b475f8d071eda0ad40cb80b30dad1c5e32e84470a2210f40d786bb0caa123c08c812f2dda1c5c1a98e988e2f1c5c06196e501da0b2c5c98233044e030cb72867b0c6638bc64342cb83ce3d7476582a10595321e045867b1a6a163c6438fc70d5a38c269ac6a91c61321e1e58e3520aa53b4aa68d35027e0d4c0768c611eb23ae464394b7035938d605790551a6938c61a98f5a9c5f030c14194dd2dd201526c8c0210a020ecc9db4ccfaa4e0e2a38bc3531bbd06be22286550cc2123c32e867b0bae10f422395751b2238c42eb81af091e1c5c9d08daa8e2f111c33d865d0caa10f4aba8ce7091e175c01480e9199e1c5a165c2b505951c5e38b93a11c5d333e01981f31e1244046678d471cfe39cc73a8ce50db2016437294108e2f175c9d08e831cfe39cc73a8ce51c6a14041f187169b234e8472a41af8cc2123c32e80c3045a3644b728447023204bcb768dab1d0638bc73985011caa381c0668e35032e3984b7580e9056a0a8403393370e1e06bab76c08b182d5bae71a8e071cc2351c15a80cd054205143a65683ad063c22b74c01305391c5e1bd87710e2e4bb2718c1e703de38c2abad3db03f255d4a1656e785fe2602b72c03303e60152b71c0291fd536460ed8efb1b215b7eb6f8e0f0296363ab70c4cb0d855b7e0a481451b8d44868908d751cde04fc6f4559f8c4a1992719c6270cd136467198d9099df0d4c6774f09805e567a667c0ab199e00bc02a4efb806601526b4cf0907663bea69ac3531ad1346eb268d350286050468d4b7b83162deab6ed3d92a715b6e7268eef06a63b8ab6cce45016633d2667cccf2db15b4eb698d46adb333940568d46999f02cc0578cce9de33b6c1a68ef0801b0ebc00656d79c1a353c0a28db2ada7350c7344d5f9abe0d346b756d1827e3562b66cd83027e37d2b64c0af1b055b1e1c18054a8cf420ca3356c589c23c423fdc865111e1fec48356bb9e2217862708f0c8bbf17842ad85deaa233b8c726834d1ded0d9e1e183670c5a15041d052d7a2f618d496b4e5b84ee396a7e0c5d12a21396e7e0835506a2396a8dbc21f236e09bab5cc6e727bd5ade7428fa109c23e92035c16d00d55ad6a9c80a4ad63092c38856af81924c8ab56c08b08455aae1aa8f18975300b45d456a386a23982b4dc0c508455a3633596878916038ab41c28320a95a0601192109d6b41045744eab95be0c2454d4e579cae39241a88e649d4f020400e4e399c723a9c0f681df1d693a9e71c8ea703c63b8271cc1e103de07ac7554e3383c607bc7194d919c72078472c4d359b22380c09f8d34ac9b59340a4813d028e3472b26c9ed027604e46914005849200125bdce0916f6352a562d42515893e267c48d1507c63e92b1fc6b302ca1ad2b1ec6bb206958d60f381eb1d2558ae591827b13a1588e2cb82090b7609ecad45281896a4a02a5bc677041216eca5b9542a9070824a41562186fa0072b0ec3530575095e0df839504ad42be2dc8595096e4d948848347215d43be2dc83d1096e103487795aaac2b1f84a7e4c198b7e3062b07c2fb26c949861df8422a3df109c8f796169f9b03d4863900524c23f32afad6590c7e49544084fbd896a0f3c7de4a638d7e298aaf6c16f0671578e1ca8412a0ef0f4c83b55df8c6e42ea5e5c0f51795577625a943eabb31eb4adbc30b21fe57a293ad275215956a633a83cf0bba1f7c84a95d90fad55ee31e869e84af024c2e390e704ae1d142b79622a24f00bc89352f5877e4caa3bac6310895003638c877500191df606283bf25e90eb61e383ac8dd31df437445fb819617ec9e251138ce255ea87ac30d21ea03d48894fd3852e0be431b8fd2a9a71744a694b7b82762deaad1c99509a624228dac0170539442e0d181d4874746d4a9383a2897f12fc885857928492a2e31f863b0c7a2a2aacfc0bd00a9565e01981f700a956062ee907b20e555a67f495f893ab16ec2dc85b513a91c8e3228722aa67192cb1e4b5b8af615cc5ad4ce78046008400f8ce6aa5318fc15d552780360a72967c50107664b3aa8aca15052a297a132c265235a163a341c5610c1e1a0c24a54f18c6e0bf4576508b864e03d48455311a6224a9aa73c0e51be9531605480a7002e013c0e854c189a64c5aa59c103284952be14b82f905b552b625d9472a8c312e4a3054aba6ce1ea2a29d4532d0d529e3239630a92f0c4c14a8675084e035c3f68741256d524e2cb85e0a90352040e854838b761f52a40c1f503ee199a851d0a303a151ce18a863f05f60a64a35d081291e44fe3ff9132985b191c89f9111185a199aa30c2fb26c5517e2cb95eca6c716749b191d6a8b318dc499544987620de2a22c5410f3d50f607181828e5f1cbc567542b8b7a4cf28d3ca87234e2b32a03c29717114fc69ba8b59071a2ed27eec30f20e23f7495341a7842a069a9f3c17501c14f9602d80faa7c307fc0fd82369f970c547e59658a5730524388504b85fa412a07ec0cd028a03f2905c1092981070627a8632812b482c342400b8d0a1a7c86287ab2571001e05b86c8800b077c00586ef012a001400381c0a7bb11840af80e4a563)) (q (ReplayFast.packedGroup 6 0x13ac49a830f128d00063308000914353740e840038ba609ba000c0010cba33e4001867b087a111c091879f26b619540c991070c66013c97982368e3f28b4089c4b71449000e33d81130d4a135432e8003243e55241cf836d2a760dea0c1cdd11e2e0adc75740038002044c32e86a90d4a1ab40c881852a76123c0c181250246000a0c1c1632522084cb7293d880074d6c247867b1142000c4ea85d708423fec2408277052207e40c194ed0e3d22863cf933903660a7421d471f8bba22843f342cb8af21c7a089ccf90002044c32a953b0cf6048c001c23726b610f400141138caa54e4000963d091e122c32e819119ea12042eb82772dca0a44a7a81f9267233e4a9d9539032206142eb842102260c1c0ab818329ee2754a7685dd0fd21d943ef86cd0fc241941ae82cb25fe0be467542cb99ce4b845c88cc2830713249d441138d722ff408982cb030533e6092800099eb197432a968c99e73c647a3834b1dd133c600e90b506e133beaa385dc99b7336c79083491e310006b43800099db4dfc7788357069e3c82122c2450e2133ae2668ad315ca54245644ce98b2a4df46704ce7946a2944523878b1479338e4ec89e113ea1e2c4f44ce18c6e5a1266fc017021d3376175941299b70d341a98f4699b3050409f8d6e99af335c09e81391b8d335e70781411b1d335626a84cf021d334e7348e55068a3982643c2eb0c652ef6a7a91db203927b64f68f211bc60ad475f49ed93da375c1588dbc93db0acc15b8eb08e1f0acc15b8eb280f7346c03d46d7896a12ec4bc44fd87420dee27c9168859702e403396b525cd079e1658f1906aa3b6a0d7ce452d46395203fcd291a86378a03dc9ed2c9a34c40a58d8c801304e40a08e208007504c31940018bae1974245848f0cc219540d7870f088e00040f386d706f61324001835709fa00241d9834f1e4a1ab47a0400987fe43941ef867b0bae2ef403f8ddb178200246da843d00f618ca5dec02319ae00a4073921120fa0d841cf8cfa89fb13241ef8f2d19f2375403f83af19aa3ca203fc0e72dc5000e1ff90e507be175c0f3867b0006394c5ee8cdf1cb210f431980091c5a01ee98592f280130ecc280932c80070f7c2eb81e709fa2ef40018cd300fe0dd41b08363073e36a2001c023005203a483e921100060d8400486e500f60e7c67144fd87be369c27e8bbd99aa39c227ec0e900523fac670437b8cba19840d7844700021b5c2eb848f0e1e079c27e837a8daf07b40f281eb0dad13f6330865d0bae13f464383b319b24fec05f83571a02376c5de8d6299b30d5c79c4c87990e0d5c6ea4c878bae321c9fd80bf06ae33e46ae8bbd827e09ec38844fd8bae13f45de841b06ae375a5dec5d70836039c0148bbd2d9e0d5c2228f34977b0d5c67e44fd8bae13f466c8dd501da37ac9fd80bf1a4a009c5de4cd98bae00a40738c8727f602fc5de83571ab9321e1ab8f2a89fb0d5c67c437b8bae111c32e837b083639d21bdc65d0cc21c3c22380010bae123c0f381af190e195433d8cd919b62efc6d88dab27f6013c05f8d1d00b210f422286331b5a0f8ca0886e50ece0dec27e850125e6366a66dd03b0bae336c074841b1ca9336e01485d72d9e336c9fd80bf177a11146a44cdb888a39fa66cc5d708363392643c5d7083639ca5dec059003e456a0f3c0ab016e02d42108ce48003111c38781af0cc2123c245865d0bae11146438ce7177a0f7c0f3800119b6335681c92f6800333640768cdd0046000c83e86e5000233a490840018052000403d8cd499d30d84004807b073e33ca66eccf12dc6372266cccdd1c86367c725802901d20ecc7f54c87888a111c38781af0cc2123c32e85d719b2321c5decced1c7a3b646e28ee11dba007c01480e70766500c5de86d4990f175c24781af0e1e336422284470cc219740f3841b253a39140768d6919d633a408d8c870046000c90886e5001201ec6774ceb8052372a674c0ed253a33a4011800324221b94004807b19e933a66788b8b1c212ef60f48bbc99cf0ffc0558420977b2ef47474cdb99b63bf41d58f0099b70ecc1d78ef899b302ac21196d883cf2ef40f34717a82616c4b20823a8e1f06bc330848f0bae04bc3878cd90e2e4c9cb5547178bae1c5a66cc48f0cc206bc097870f06ae123c33081af025e1c3c2eb8353264e3ba25decbbd1c71079e0f381ef1d21321e1a98ee68e1f175c38793271ca91c3e2eb870f264e5a8a387c5d70e1d2e4e2eb93268e2f4c9c76d470f9c8a4064b5646d79c722ef474b4533833e50b2165c35306ae3ba20d7c6550cc2123c32e85d7035e14cc16586d7088e11149d08dd71e723cac74a8cfd1e6a00a407383b303d202ccb6746d78cba123c32a86bb0a6619842238511023204bcb768e171bae3c6479c8f2b1d2a04e428086d72d06553236bd6e7125514ce33d8447087a55d2165c44505950e8e1d992d125d90b2e0d786bb0caa123c245865d0bae10f422387172742339c28880ed059636dc7508ce91d3e3a8c01480b3076607bca0186d4859719ec16581f3278618cc1d1853306a63d721d1c1a306020a72165c0ed074614cc1658df28a67079c07683531bbe00a47ac8d031ea202cc29943a383ce03b408d8301074637bc6f58df319b236f41d983e3016600ac7f543a3a9ea03b41d18e271a263b2c09c80cd27be0ad48a280d88747) (q (ReplayFast.packedGroup 6 0x35c655a84bb15b9353614e94131a9934ae6d88d8e8287050c0a0813f1ae1050e6f281431a553abe1e2946c8397072c13741c187820702751c0df07660eac64c4ea1861a412c3af96769d3f133c86e4e99a1fe515274bc63b28553a560c5831b1cd93a467cc8fb31da50a2e144828b00a93a3e1469130985712dc6154e83866a556a73fc30d0616246273acadb13ce45dc54b4e738b3a12ec5a04e71861e0c6448646838d161a0c3444e49896e392220fc63f083d279618a90ad214e279272dc6730c7648148764c2bab6a0c3c0059657102212543668c2a9cb34c4c3014e53861657a2725d05f0b3246bc4034e49a12e42643444e4585863f2a721c811001538fe14c829714052d9e5b388ee9c7745e412c4e39a87e4bac89d4e358982372253fc5b514fd38c62ca90c89c5f3a246fc813f1b0d38162ca945b16f936a68dd868a9b334634123824b1aa9364e925868a8293364c6cc8147029234ba6cccd3b029636626c9cd751bd205147114d1fadbe347a69bc36307560e5a693cd271a8a36a40a28e049a4f349c69b813f1b25349e09d81391a4d38b63718c4a98ef033463b4be184f62f82713d6551d19385e21a8ff098a30c6c6284e138b6e4832708c4c92c3133ee0f98cfa97970c845e54e0f8b324b5a6e3c4b7211531de0738c769aaf1654a7e461785f6185a2a9c5531b8d0f9626983e487d3165c1f44073878a01ca28cc5bf0a312e2e0598b8a8d1b18dc3464d338cfe513a68fcd571a3e051c6994e0d899a14bc5724d3f9c76370c09f8d5497d355b45f48d1f028234fa705c311061624d217ac31705e916262bb85890809381e32795449c0305bc61acc352a21075e28f81d6977b2ef41d04da79b4e0cea6f9c5b10596101207ec06101f936fe15982b11b7d3586aca950a9a2334447d14cff9ac21c4467f4deba0e641ec5ce4cfd99fa0f8c7954d119a220f8c7c34ddb8ae615ec1364dd79eb63cdc1a98e809bab0a1414180549ba3040408484da9b9b504c14e81a50471372e175833c86870bac1a14dc9a12650926e3c1b5267137169a885dc9b7b44e47464d8d817e480a67cc12f1ad1337656482f914690fe61fc841a836306c46c64089811200048b34c2d966a0f445ac4be38b2a516cb42453d9c925b446e6440799f239220e0c3c507fd0226044811903810f5eb3e8e668383022400085d71b7a198c1eb86b1038230b42ba85872d4e2f8c29e8407047530b600080891b7a175c1eb81c102de123c21e86470cf618cc1758c2d023608dc88f82012d3a01541428338985b07f497941c1811210f422386470cf6070466e925c87af36f4331848f087a191c33d91110d6a15cc2c1857d0c660f5c616911f277d0f5e223925d07ae504a6dec6470cce046c6dbd3e10599321e3578c869b6b02bc0598cd09b6312ec25a89e884af0ca412b4d9bad9a3a1269cc83b037e20a2562c3d509b1100e69c8f1481132b14870808909b110062d884030886100238bc5b10479022656280010bae123c26487170112108422392489a733ab428b8f02811302240c881348e2f132424787170842111c09783fe8e2f132424786470cf601240448d39088e10f4b5083ff0c664e846a186b5066a1c5a6c6c5b11a9b085411d4d438ae6574a69cc04f0c8e449c0bb80b926821ad2365c1970d95001605880049a6b34d46ca8d390296387a69acd431a6a34a26a1c149028a378a692cd4d1c1605146d84ac5888a2b1265cc2c319712b166da90e90c8e1fdc2478001158a349409a86470bae350c7178d9a9a87175c20d8d8c9a4b191c6da90e90fee34940008d430d622b1495894250b1a508c0c980491f7e0ce48ed826e9b6b349426c4dad917e12d44754da7a3b60a740d2826e9b1f273425b89c69a4b123c3238ac50002175ca318d2502ca04d46c78d9b8186416c0258c129b1f175c20d80011b1b3a147af83551e1534963238001158a518c6c6813520aa34926c6c48f0bae06446c68c1300960a426c6c5d708363d7c7bc83471e1535a672d96da9ac7030c6094d5d9aba38346d981471cdd35766ae8e23028236626aec13d2431350e35a86b70b025092562c00102662b142eb848f088e191c099822b1a86509487487f70af2160428986b505ca44b48ed866722da447a6a1c4d9024a10f43238d5d1a864fd46924d5d8c8e19ec6ae912d17c618ca6a1c125091e569c6a18c0c9abb18bc33d86b104620cd48da837b22e52b166ae86470002136456290e90b021fdc35a812f05ca504c1654d5d8cf610f432380010bae106c0978cad0c6604dc6ae8177066a0a740d18f0b1b063b3412487111a29357633d86470002175c20d8cad0c661ad42b985832a76504c11d495fadae257c69d813f1b313526b318f1492bf04ec09c8d2e8daf1b5c4b184b712bd350e05e8c1292fb109c4be4d35828e35ba698c54b00a9349607181789a4305040a18d2091434cfc4504d1d896e4d8a60fc4ed0c6a491433a8c1e9a3736b40a58d489a2739a46d581471c0d343e72081471c010f5e084955880eb0f5c03a4d0b8aea16141fe4d07869638fa681c5750b0a1012680c3d32c4233c267dc25b052133e66e681391c25336e68787111afd079e1008f08835f079c0d74cd399b6334a119c1f32215089e11382330b1d33d62bc8fc499d715ccac643bb87760e92201c5b10805339e03780a893ab) (ReplayFast.packedGroup 6 0xa6415d513988363d6a898cf8d1bdf114c6f74325864a3a64af45119811a104a7d9c2771f65442e1dd910aa227167c9d2454b8a9619aa2a8c551070e1e7a5d7c645175d442e88c83a6a1fb16fc20ac3950f1a43ec20a959320c12f3633a85bf1799432e1249286a1931744a3e5099862a297272dc4ef1cb5126e1e8849aa0935844aa15019a2a2455a7e2d155231e2dc20e6c1cd0a96534252bc31914ad2f361ca84ef084e4424ae290190f52023410290fb1f8a09d224dd6572cd2395a16fd5b5061e126c5e6904905bd422e3aa8e528bff15042ff8aa4a0f714b43cf505f8ba2073c2954e4b89da392a82cc7e129a90b7e9e882dea07719140df831121fa418280ec2c3293540661e890592c2d400e21991f49893165c6244519872a14627f5c38f20053f2e0bb95be9f8b06e48304fc385325794a944fb3811a09aa7d7c637222517fe911879e87fb17fc1fe4f878c8a0a643f74f7b8b9a0a1ca5a4f1d89662df272bc30f276643125f9c30b17e538f671e8e569ddb068ca404ea9a1020b0c9874e098496094475445ff8af216042ff40099c1200247364e3d9c7a3c741ab8eec9ec32e6c36a4e0b9c162434184890a9c370c5c18683131341377e25284ae828f386c7a381471bbd3bce347940f0845344e2fe9260827b04f46894ee79dce0bec17f89209c8f53ac77983491c8d14ce11b93e10a653d468e7821327613b7e02d806119a13aee2bc85810c0501d610f80749c1300247044de79ae638840a28de69cb3488c81c93ec9c9f168c72c43c38786565a120c241003250da71ec35506a63b7a6b5ceed1ad6092475d4d978d2e1b0a004cf510012365a70fcceb28ed341e71e8e5d1a0e393a6cad6931dde0d2477b413d9b2a04f409c8de29b2b387c0a08d949ebb17f43614f51827a04e46f34f4981fa4e1ca004f418566472279cd0b523ea007271fcd731bce04fc7364d1b9c7e54520a1c1431a36554a796c3c72d3514262cc86350a110b8631b829705c13cae7d68dfb08a63e62704ce09028e36ba794c62508953c5e2d88cf52196101410c82152c4137366e6863299cb13846724f099e123c5a792c3d50835194e329863297432e84afc4f2195161a6a78dc64922d93c5e181927113153c2618183211e11017e7b98f7509c239a202ec05f00ba15c2784c32d12a90dc6545869e84370efc1dc83708397086c0e54f01a6d64ee430147d98ab21f6251cca391f45025621380949dfb04347df4ef98cee501a778c103095d37466e88f588fb33f0c3ec4eeb861a29a2732ce651ec93b867368f7b09c23dfa567c71527891f6656786c32d6e1f647708acf0d86137c7464ee792ae0be44984ee1ab5a106a746ce8d1f613b760d98c089cc737f43324e618832105c02a4e41a70e03f26e8ce6109c23d5a567c7d924b616943ec8dd1159e398c7ac8f651ece17f42f48eeb06ae0d3c78d8f4909be05bc7f283d519ea1a3c9d741e983d24b3a567ce411ba22b3c7d887d91db219f42539395067e3a2c1a48f80959f374426f8ace9db310c4765c4df09553ace7be84e11cdd37466e884df1c831f640818135010e19f421894250b0216946fe844b0efa180c14393eb01c60cec0bc4e3d9c820d1c1a28e3c9c833b5c1a88e409ba31f647468dd1282d28e651c8e809ba352a410a85a5023208f42fe8e8f0d1e375a51cc4e11f3d1f663ec8a390d863ac251cc7d914721f6426b8acf1f6135c684b8608959f3a241aa8fa30bfa3c3a3d2c3d10f4a57023ecceb30fb22b3c6b88e8d05fe3b9c0894d71959e0bfc6b881138976044a6b8cecb0d852b3e3ec8acf167e12d45828edd1ae21b0a567c7d91db22d8477886c316ba3a342db8acf09b620543e08dd12a3a04d44f4827b1dc2575c116954b161d3bc676e8ed916c23b2c5878b2b0b8646e41e6881525ca1e349f84ed99db21b0c76e4ee79ba2558a770c5e11c993b6676c8edd89ae3a3674684e11f5d3b6625a87d91db235c45904ed9896a1f647658ed9060e0c6c88a86d69db3109c34287ab15f60f4463f849d163203cc5da92092446112a765c7d91ae319e404585fd051a0a3cb6383fe93d7475c3d586848fb327ac6b88add15a6109c57987d91d621b0c76c95cf1d953b6655e91d70f5645443424d7193d61f6451c8d7105f2291a6b8c2f9147a0be452c842705f20c3c34280950f5603cc8eb8135011628b23ecc9eb1ae22b7456984b5157a2bcc31e8427011604d40798ecb15de1f644089095093a0f445644ecbaaa226fc564831907a21a1475fc7ab093935c66b88eb389ae399673284e11ec135c64f582f9148e27ac6b88427096a0be452c871f061e022c3428135146a1eac07994e09ae30be451e49eb93d628e46b882ff1d66285275cc31514bd3ace4f58d7105fe287c17f8a1305fe182484b8a109d63135c7d84d7193d60bec51cc4d71ec927ae25b89eb1ae22b7c51c8eb10d864d7c56b917b0ffe3f24b2c8a5e94730bfc50a49eb897612dc51c8b1105f63ac4361935f16aa45ec52487ff200a4fe4aa889ea94730bec75886c305f612dc7598a390c6e2bb45434eb3861e0bec25d84b71fa6435c38f881126be1b348bd8a409d633d8c2708e669a97352c0a58dae9b1f17a46c74d918af216043024c0581be364483e8c049b6340fcad8901a8ca319449cb4b8f81be0f8c5c74c7b817e31ea6c7c5f50b1d)))) (q (q (ReplayFast.packedGroup 6 0xbe418785b705864204a29912f0eba59ba459c32d0c7e18dc14a82ff058622cc343855b20e22576954881291671ffc7e492a0915f0b0c17f863704c60d642ad93790ebd159619382fd1746412c3ff88111fbd001e7fd8b050aca2c1c00388af2a762572457ca2305fe22cc0c58a6d06260b0ca9e93010ebe2c0c366917b14c62c02003ca23160a18dc17f8ab3115e001c4ae818b1d4229b2003c33714da452c0039685160515964e28565156527165118ffb160a0bfc4e2895d031639145364af5896e1ee24e2c3010c6e0bfcb0f9115138a0c1c536963b0b8a42b458182631026169413b873b2a365282457c8af160922c67ed86cd2792394a457cab305f6271410488b314da43cc3aa90ff0f8220644578b01215a2c1c5318b0304f616ec2ca85dc915f29b44e2949f1565083691f8cc0800f083457f84b7000d08363ff900522ee271440587650c8e407a003c7ff200a45dc4e290f3041e08342b485632a0e202436790c7100e1f0432388b1115e308c07b895d28c61afc57a9109160610aca7e84e31c0a2d0436283b501de07b4003501fac622574a9e82c314451596536856505f63fec58245658c7e0c8414c8565291e3fec58295b51f5e288a607c64b181d3f9e1048641037e44d2799c4b705f6470c24a4d8fa612363a75cc2970c6e0bf4ad2944a9d4f18dc17e944b052e5a623eac5b90fa93a8e80f911c9b1f295c6c743f587ea0fb42c74e3b872a47ba6efc5a518092fd65fa892489ef13b431c84f69bbb50843364dcd85fe28926d6c30f2131363e4d78309138135c61878eb89ac33dec689cc2b235a4492685d0b914bd340e17d82ff1435339e320851884d347041348264877b31048c58203077900de01b8ddc8bcb00dc2f245e7806e179a660c03719cd117601b845c995b00dc6e64653806e194a113c037044d32a601b8d8e994300dc9c94c99806e41da648c037236d099601b826498f700dc63d410b806e042a643c0372a0101c601b807098e700dc8694c6d806e559a62fc0372ac1316e01b902a989f00dcaae4c3b806e40a2615c0372729308601b94a4888300dc2204c17806e4faa12cc03704b1303e01b9214981700dc8e64c07806e4d1221dc03708751fde01b87f6980b00dc8194c01806e40da2c7c0370b1d18ce01b863297eb249c496891f17ae24225f7c363072d2fae263898895530bec5544be78b9a578227ac61d09e92f2690b9616977f00dc33d8c86975b55bc85b89ac8c07167c3014b8f8c6e18d45134b8384f60d7a5b3c5b72c922df2554cc23227d286604692908d97415c01b80bd1c751a5e1898fe68c5f0be48ab42e185fa0b82192c5c506490b7e17d82de8c47377c86a4587896e35c22c2c0cb1a2515f617d95728aeb0bec61541e98b7607a21f8c06907e107362e881cc8ab316fcaf145218a423582280c6752be913ee2cb95a889f3007c8ac44f78c8a525a27ac641297d07a6185904c83c7008436540df81960f14a4540419b5a12dc25d88b4806f2f9c02081e909ea156427b865d09f200cc0f18031177e15d49ed84450d2e15f41ef8c17006e04645c78ca0806f161c31782f308fe00d475180df0046009401880370daa1dac6488c5b09f60bec62f44fb81be30042808c6c89f301049ad84fb09f23a9a0f1c58503de078c6074585989e078461044f789ea0104b4544f583d2156431186610cc607fc9e68bad01965b54039906701be0dcc27a84f718162d9a2bec03701be13dc27c848b20fa286464c8bc9180907a62ac81e900821984b4f41e9808230ec5fa404181be0dcc0998bef1ff61564099857d0b0a08ac27b84f909162864554812f0cba305c6508b8f18e6175c5f580df0046010460381e9195116162be86230b0a2e0c60e45858afa188c2c28c1da25a199a2c2c559026615d4348857d025e0f240f38cc1171e046cb5090e91b5a12dc45a457d8266037c1b98bef026604bc2ac857d078a037c1b9858527de3abc02496a097df04bc681457d8aea15f460e86030266037c1b98d0b0ab2122c656866117de04bc5c78ffb18e71b0c0448b1d117212dcb528b0c983b156432e8cac975b15643308cac83d306340f4455998e61562554cbad15523072639c13302624d6a61dcc3b06aa31ca70bc4d9066a135a5eec6bf08352eb6016802717592f061da947e977f2f045ee80e9177d2f0607380ed178117ce2708f328bcf179c2f94ddd8cfa40b26cfc4dd1c2e137a687cceb046e33d483581b699cf339c2c74cd799ae343c6cf4dd9891602226ccc5cb09b9142e11b850b04792ea62c5823c877b54cc6208c25077a300a23cc42f27fe419c23c457b83c62ea2159c1751869060e15981831bba0ad475b44638a42118a0ecc1a103b113f66cc8ef71d5a09446ad446d8af6458a233c46d08ce13f26dcc47b0c5a112a159c18305660ac46dc49f18c9627c20d0c1a12a6136fe84a910887e30fc41b4470f8e1e36fc6ec51b388f218c48d9421b8436107221bc477006a10da231c213208608ea22ec46308b94836121833aa0874a44821826aa41334c4a68448d891a0152902c5411fe944be18a863f225e42da698c5491a61295e1878a5689fb0ef427e5203866a452a0cec5b1033947d61888a96a0770a54161903aa3770cec7c1518d8ade1f6a8b9cfdb295d33be67784e6a2d341942b09614a2af0c2416194eea2ab) (ReplayFast.packedGroup 6 0x3ec0e38cb905323b8c0cb8353058a3ab415980588357003c0b980f3011a05ec15784d7001e39340b98dcf0132090c0278137092203f438186f70e2600fc0e38ee3032e0b0c1628ead03a24cc40ca81ab1d250abe079808d001e05cc0bd84d51b9e033403081371c9a113463b86f50e0203ec16781f7241a02620b9c17303ef02640078ef704a207dc7564099838e3b8c0078e4d22a61bb437183531dde0ddcb1a8e930132373c09b86ef0dee00fc1578c770c8a03cc0468179060e0334073870100c202bc01380fd01f60b0c21382b286ef08d487542b38e2600843f186d905b6120c3a98f0d0f2a111c22c83ab1dfd02660b98099001e07dea108c34832f0ad401f4099832e3ab40e38ee305620ad404c41c7809e0b320cbc00f1c9a454c09b86ef0dee00fc6e780f3011a065c183817f1b2a003c726969502665aea0cbc137001e39348a986ef0dee00fc04ccdcf02e63bda01fc0e725a5003e8698dcf1e2605640b181651c2a356c77b8061001e1bb4380902d024a3bba007c13721a6373c789816302b238540b28ef7001e065c756803f1e1a356c128826b00c2013c9f4913b013202ac67b90671e163c0c1e28421072a4ff48ba885e807f0adc6ad8251089a03ac229902b1e061bec37c87210de24fa401f81c71e161454a4241978066013ca4a800f21a6373c0cb8f0d08a63c0c1dc8f0a80b34cc4749400f9e1604dc8698dcf1e26056470a80cd00b23c3461786f90ef21bc40b18d5b00c200a402781f707520f1c1df83b91dfe3c0c011836317de003c28a8403032a074c121913b024633da0fbcf13019204dc8698dcf02b2385406680591e1a30bc37a841d07be0dda02cd0d31b9e3c4c0b28ef702c6356c02781971e16032402c4197878a3c2a02ccefb00aa3ab413582510b41013e0278e1502220164160804f1c2a046c6b4404f832e013c02983a303ee0acc7268123024e14e481c844727de0ffa29cc45f1e250ace0fb83a3032e013c0c282b309923c2c2238f131a86409483f95fe856701641608cf883ef016416081f71b9e434c15941f780b23c341d183df058214e472681f70dc6312c67c8cf683ef01641d183df0a723934066802901e2076c09b86f51e8247247898ef7056a05dc7568d5b03ee07c40578f151d260ed401086d48a73033409b83770dea3d0429c43778dc6048c67b943f06ee356a29ccef702ca3c4a0cbc1970747013c029841d1e15065e0cb90d300b20b04159c2b31e25065e78181971e26016416083df1b9e03a472683a31c2a14e46ad8177186914e66e781db015e14e463b86f51e161b8c83e8c4b1dfe1df467b45399b9e076c2298f0d20fa111c77f43a380b20b047008f12832f0e8c0cb8e1487470ddc6ad8dcf07be016409b80cd00c23c4c0b28ef71e821bd43718701287e40b48358cf686ef058c789419782b23c4a02ccf0b1dc6080c02c819721d239340fd8e930042013c02990311d5a00ac0ed877d1dfe35249d7932728660f7c1fd85d72bfe3c442a385cd20aa356c05783a31fe6200c1b0837709c21dac78686d508ca039c6e743a39e2a3c0c20183630a72521c1bb41979e2a0ecc785877d1dfd016677190e91c9a013c02990311d5a00ac1018f1519ee01640cb8f1302de38541d183b507660ebc70843a383b6013c0298b8b1e160f7c20e41979c9a039c6e7817382ea3c4a02cd0e91c9a33dc0fd8e930042013c02990311d5a065c10181db026e3bdc02c8d5b074605cc6e743a3826e076c02780532062080c0fd8e931d5a065c01090e91c9a33dc77b80591ab602cc78a80e707463c3495e86f9205638540b68f128747039c67b80b304063c54027805320623ab40fd81db1d260084015844707463bfa875d3df19ed05ce0b98f1280b302cc756802b1e2a016412894050dde1c749a181c3056e100c6e792ef1e1a03bc8d450e9824a048c9f050d3a1a6435688b8f0a9ea308dc6758cf51ea1434e0af8f12a13f0f1cacb508b80a6076c1cf83612d0141ae0948eee9c233c347818eff08be488a3e9c0ab01451a9e07380e11b9d178667b83e31dfe111c2f0443b9ff60c0470882ed20d610ecaa883330d8510ee18093911c220bb499f810120d62f1c33c82170fa6022c0cf84c91ff607e484f83ff087628e4063908b0d7e0a4221dcffb0cfe10ec353908aa0d70c049c88e11267e0bb42d88101002e19e433f90eb20d6085c3e9819f01c2434c84f8c011f52303c56250d38202022c1ef82430666137468c8d8b1c720444713509f8602085c3e9867903f23984982508b86021b0caa89008a0ef0e0c1ff506b8b020c0470882ed20d6132491b506b8cf2098418082170fa607e406585ed0521384610b83010116384494c504d8c7e49fa137c34124d609ba71ac1091c692f165e2939b0cd540de2e986b4a067406c0cd904528f940b616992aea057033415b80d88a3717040df851a88f3038423c4e379aaa0ad46974265827e38da0d0c287042619ec61586470d7e518c8a585cb0c0a099400181d50036005c0d0808b07b940a60c980c72d7d407e0189196889f11542278df69f9b3e542288dec9b3f0d047e34cc188221e3494d4c879b2e4742611d4910986367a583c64b190d2c0680280f5061a4f447e64aff85f6082484f860d0c2242248454ab38c961504552845f0cc929b631a9684944702bc20849c5852e)) (q (ReplayFast.packedGroup 6 0x1dae38087791dce062c3b58435099e47643da8e9f08351ed62678a1d1d02510c53382c3059a3cda3b5c7b50e022b4c3b58abd0ef23b9c3238ac903161f4c57780890fc613a47cf8fa10f6e1aa43f7c78d18921fe426647e395a6062c260920101ca488c3f187ef1be236ac3568193022202ec69a47ef95a6035c53347e39bea114c7c847d3831616942e586bf20523a123dac70115a61dac50e87791dce191c0c582f708361ed427484810d7e19a48a682cc8f6b1ed464187bd14cd1dae38088a90ed51df608887d88ef31c0408188a905ee2b242f68abd0ef2530457947798982170c1e681032abe2b4c97291b9099a2054a12878d0b0210341c68bb50c92312457745ed89860f542d8808b24b20dfc2f68fe48e030bdc17f82fb10d61c04b60877902061df42ce84bb1422170c127860b0c6a1a6c6618815098215442a98783292a54bc7ff477d85f60bfc380886b05ee1df23bcc70105f60bfc43582f70ef21df6041837f141d1de638096c11dce0c6c25d941d25651c0617d82ff14221de497087010efa3b9c2ce84bb21861edc3c1945d06e6130424592008efb572c380c77925c20bec17f8701131e529c17f82fb0ef24b845098a110b3a0bec17f84bb27c6139c40087b719861e0c3c685ab28ba1fe41b9920509991de617d82ff10d61dae17b867d2afa022c92c837f0bda3a8c1fa470393763214373470185fe0bec50884bb0dda530477346ed95c2430a2a7c6ad0a9e40fa373c5b923251b562e1809319811abe3579124849f16742e186710976472c40387ff10121e0c3c68fc90d9e3ffc8c990c1249e1a6c388824f0c26563a357c67d25ce3d4414291e322f25092353c213050e526497391228d2b5b04b614521ad82296210ac2152932173497385a5050e56fc0cd8238895b28d452c85c3143a0c3c04190c5102a1e349ba85210b021724256945114a213441ca8a3c8a4328d452c80830b86287418790c5102a1e348c9808d0cfa178434a8a3d2abe3b9c049899d050e0cf429046958b860c3c86288150f1a4dd41c69147176a2942041c5a50bc20bdc0418a1d146a28b452c84c307aa022caa89259061e170c4ce85ed1fca03cc08190c51dce205c0c5870b2025020e2f082f725c2022c92c80830bdb17b46754691a5c228b22f0cc6f10fd171e22291f90cd1168650e899d141628f451a87cb14a1151e1dd93150cc914e62cf963688f3165c23c437fa4b255f41df808b261a4e841bf819c88fb0e547b844798b7609ec67744038b6a53fc23e43a38eaa205496a4341a02a0d021bbc3d1096e109cb0b8f330f5a1844adb42b387a20aca1a0d00f0f562baa159c2fb01ea2c0418687ff254a5a143ab860f1d7d01feb698cd900fd0abe028805308f109ce3138272854b39a43568e84854303840e3429f8182064a139d3e7038d08361068c910145078635d81e083ef0c4c184895483c32fe434841c7885e36e20d5c7a9102a3fba0b9c6bb24f9042e2e983332c4903ee0958cf481073a8c61d4075810601d206dc4c91e71026609b8c9280b301646b2804b0599016602c80db1aa2026411a822d1ada03761a8800e8133026401980311c6e34bc07480fb1a9e04940888d6d1a763b7c0668d8b01ba1bd4380902d1b0635d40b2911681f703ec1a98d6c81f7036c6a882c104564e7206dc099006234bc07482a11ada0494097811b0266353c6688d3b12be362476f8c7725d21bd425a8e2c813300cc0188d5503c234bc07480351af62edc5dd846b08a6115c22a8d8500b2360c22384451aee36241d580991aa20a7c15282a10fde35b43da812f19a25b3c6da84e881330134024917f193a108202cc033006238dc434404f82ca324a013c291001f009c726800f21a9009e785803f1c2a04740138f0d078a003c61e8f1318f6356c0278cf7007e38540138f0d001e062c08d80591dde38e41218d950d2a10f47738bbf0681016678885e1009f009c7868f0b078a022c9d7403f807e009c7868f0b078a009c78680f300b2111c77f843d1e22013c6ad8061001e3c2c789809901ca373c8ff80fd0e0a13643738ff128224ebc67b409980b23c4478980271e1a111c77f804f1ab6018400786a703161134230845f1b9e3c0c06680db25d20d8c1d586f5096a479a02cc027088a3c32027cf0b004e3c340078c3d078a31ea013c027009e3852013d6c5026233dc013800f031603846e780cd00b20b3c9f296b90e090166777800f09963b9a027c11d2d8900fe0598cf7001e02bc6ad80670fa5009e09996c4801f071c0078c35004e356c0bb8f12804f009c70a803f02de3c4a01fc0271c2a003c726811b1b29009e04c800f1c9a07dc0b98dcf01e602340bd8243009e04dc61e81ab0d5e0b3477180270e061bdc0cb8ead03a2068c0858668804f013c0078e4d03ee05cc6e780f3011a05ec15781ab059a3b8c35783350132009c2e380cd060e018409b80fd01f600fc8a28209009e0b3477185c7001e39346b4835304e6418c39390951fb6016487993f9140109ce09b800f009e0b347718d690412033415a81e104e64fe43a64273987a30e43aa90890b2219a40978097887a35343194059a3ae312c0978cf6807f00fc14c819706a6418c8b095e8804f003c72681f702e6373c06680e7060e02641218061015e009c09b92d9012e09cc7a484270dde1bb432286f70e02) (q (ReplayFast.packedGroup 6 0x571c4274c6f84ca012421484731122064c26886810d862bd401a8bb5187323e446f88cf072a3e3257ac4c111e332dc26b48918d021b0c01780311122323425988f100f6128c66548f1806a2ed402480330062012c0268849107618ec2de90ed267a204441786cd248a20e46048301268e209441482ff0305224601a86810d862ed4ad380f30206040444888f90afa1332448c0f311e223b445584b705f64054a83889091e315f48768af5113911ce132969d0d5a23c424884d3099e1afc23980890092064c01a8ad9107620cc41a83951f1639dc27084c10f6911ce02481932d3a00d40088013002a00bc47a94cb108230e40c583951cd211cc0a58d4491e309944788c4b996e1362478c6bf04ca1ab4214804b09aa0b344784bf9872a16fc1e884b72956585a478d69d006a23c44468887110a222c4448395084e42bc7b648f1806600c44f6474f80221d3a214cffb0851161e3ee95d68853161c13288ff0d865a7435688f711e223ac56c884709aa233446e83d11916190428c8429117d2b66024802f006204dc0c9807e91e30124017803109a6064c03f88468e9b32dc46e803323ae23ac2608c8d02062334a1287f91e3623da2c3c265006a1b0435f8bb5120e23dc87688150f1a32dc46e8531117e1fe4466453189923234b1c84d688e700c46d544298a5e4d74478426588525a747fd802f006600c423988cd119214c44198c9316f6161c44c8109118a12dc7178121110a433c42981bf1aa609946e04587806200bc4198b7b00220b3c087912b1186221406b8df08a6311cc7fd88cd08523eac4618587113214c401a8031096e1d3407993bd0f5a1eac86390ff10121ec456c8181030a045c7cb84e495b30c1c952474d8022004c00a938f066e214c9e386bf2995161e0178335020250f2298d4c1118911ce21484730a62161c3a68dd9006a3e3c0178d81006237c423b8f9f01d6114c46895db020638923a6d4c111c9161e35f84288a635a7401a8c8f106e20ec89594db106911ce2148ffb0a62161c7cf800121ba00d4018847311b5161e7fd84290a6200d47fd8031090211dc46e84b71f4610a4b4e88d51f1e312c7d3865f024e04cc6eb4531806a00c46f8844d0a62022464b8f8e8a6314c425b90dd11fd14c6b4e8fa30d7e23d464584c9117111ce32793fe88533fec64284290a621d342c38035006237c421384b722123e8c3d487ab0f06202492284c911821674a2e8f7708e63e3a3a6cffb085214c43a688df096e407c7d184811eee238626488c08e9b3fec2148531190a32dc84e8007096e13247d14531990a14c465b88dc8a63241c1e8803523722b64213881109664254646849d01e64e3c18386c318fe2ed447b44299ff610a463788ea885332dc7fd8c85192232347d18137190a00d40188c6f11da23440208df1237218f440a8813102243ec3ca86cd17f200d40188df111a200cc7cf86550cba19842948fa721ca238c4708c4b20c245ec29884591e6210a415a82ff0e99324601a8031096631bc47688d11be246e440b8f8f0d9e114c2714c85919a233c63788c5190a32dc4614c858c1218dc4374c6f8982505c0818c8c989700cc28b8ec8987b19247e04c3991b644ac4724bf988a63e3a5dfc035005e00c469340278bae0124025824304f6009a5ddc10929ed2ede2678aeb81c254ca3e9c4c124011ed67ce920101ca488c89847798b2a169c5bf8b870fbe0d54a6f470587a2184430e8f328e07191c35d86648dab024c38146afabde1a222f6cd031a3914762e0851c8a3709ec28d95211901153e2cb83cf296d146e321827b21e2146c832856320b1147632181bf0a390b4e2cb8215a0924fe207ec2151dce53043b582f90e020bdc041887f01f90856380876b05f221fc04182f7042a03f607e837f083508560c5876b061a1c0417c887f01060bdc10a82d306fe106c08882a485a7475404187010ed60b4c8b38215095b1304000841b022228e210ad4f703161dac18681370e020be443f808305ee133c66e837f083628b41528215095a267210ac4c1284a15e409191072525020e380876b05ee0be443f84c10e0a3b9c186818b0106172c66e82150bda505ca128a2d099e12b44ce9499050e1abc97395bf0a9e4bea256ca3d0126471c3c8870d02a2035c5054215898221fc07986d523aa52a45168215095a267236ac0f310fe169433e84a7006e30ac751899d145a12b68e392972025020e3b582f90e0a3b9c38084c10cfa1f4c07e8083095a33741e686d5222e26743da84a718551c1638084c10206530425642d385f2295207ec76b09221de409b810315d61b0c7148fa905a63de40ba817702ca37d46c18e8501fa5b2419d870504861bc49f44aeb8e021dac3bc810305f213042564ae1a5e6194a3bcc7791dce1c043e98cdd09020c6c8609665102d1de677387010fa60c6c3bc833d1ee51de63bc8ee70e021f4c18d8cdd0b864b123bccee70e021f4c18d8cdd0ed60bdc25984e10ef20cf473486af257e35bc04982f913391de63bc87d38d2a29623bcc6c31dce0c6c580476b8e020bdc33e8a1d11521de47738ac903161dac34a85c30636431440a88170f1a1c2c5708abd238e26fc3e98aeb16030cf47bc4aeb8cfa1b0c615821521252b8656488a918460dfc63680f3202226fa3e9cac9157a106c8e389bf067a344a3dac33d1d29) (ReplayFast.packedGroup 6 0x1640088049009a00fc22a845708a632d4210841d0b96013c9a791e51876081403183950812102c31586d311dd018e44c88c710de16647d7404f91c60e54462403f806a00c47ca84e11f363a1c226801100920134210841d0132309c56288370222509a013c03f004e23b481a8907009e12dc2268eb0809f22040088049009a018c81a89070c6e013c01388ed03921324ac588c106e6519c8e541c98a9a013a0a5c53f2b75018e2648422809f009c81a88e1120e23b425b88f3248a1ffc86391d7007f32dc46f402780220124026841d2c72308c084804b00920134424802f0062064c19e912080230124025804d04ca052c01f8011004e013c43388cf1f52018c0e484d110b9072601a8f9111be0e5461e88f880c709940a5803f005e013c7d48011004e016447684dd026e1c4468a808b118212d40988fa4809f013c045802f009e0f7c0318265029600fc008802700b23ea468a84dd026e38e2027c265029600fc00880270422072402788bf0b5e3f5445f421184ca052c01f8011004e08440e4c1c9115908460318681008209940a5803f002248ec02788b480c709940a5803f0022009c108806324b22142031c03f15ea09940a5803f00220844663874d006a00bc7d4802700b232ac7c8840900c61304a598c8c80c716dc01780590066160425095bf23a209dc45f859500c61772108c265029600fc0088027009e07262cb85b7006a00cc4298ecd1f22072413b85dd0fba3f2485c8884839316dc019802f204609ac4648307214e145c9a5404f84ca052c01f80110b2e009c0178059006a00cc3a683cd19563e4403195e729fa013c296851710be0666324852880c716dc33987df0fba1f5c7e48063033242e4afc90ed03920c3c38e8210809f09940a5803f005e3ea4008874d04a2165c0138059006609dc13f826b060e013cafc85311d0a205438880e706aa1f0468a8f5f29fa08d400ac1ad1d49004600888ff06ee005447291ab117212d48fe4015820612fa008c9010022004c00a94cb06ee0e4c47292252c7222e21c9ce4905fe21f21bbc04911e2210201fc14b04ca00fc22c83770726232c8b387c90cde1d3a3e4c4d5106519be024819309aa022401a8031009e37a47b8866f1ef91d3e044874f106600bc0188179066e21323a7cfa92d6e1d3c0b78f78872711640248011005e00c409b81931196389c4af874f19aa0224b5b403f84ca052c1bb803f0a623ea40278f78807f09940a5845906ee3de47d4969d007e23d4453884109aa0cdc40f88da807f00d47d4804f1d0a09443a6969d004a00447c8803f103620ec4178395072620d48958cd5106e38a441480f901ee541463b403f806a3e4401780590092012c0b784d5066e38a40448291007e1f247d0484d804e214a40fc8610f96223222cc45906ee3de222cc4592d3a0cd4199881f11ea21840df8841009200cc01780311121207e0248333066a009c61c4459911a11641998027109911661bb8459109a00bc88a88851052024c6b74377903e0ddc017885b06522214049805890b70c1c88a969d107620a40df874c903f0c1c1bb845910b6445440f485b860e2b62349c6470d6911663498b5b18bd0dde22c8377060e219445b885b061a207a42dc64710a65a7442f955b288e21645fc885a916f0ddc22c830b10cb0c1cb4e884f099a49f444c8317105e134caad889d17f2226a22cc37708b2213c01388a688b30ddc22c830b10c91166183864717b50dde183867b0d262d6c2e982130b1d09460188df482970ddc132802f006201647bc8251029637d2128c8b70e9a00bc02c8f7904a211648a58c8488b3452c3a6802f00b23de41288fa909ae11640818693284d3216024804b009a212440f869316b631cc187882e916f51943a6802f00b23de41288f7b08b3219c18a884c8853109c22c437784ca1d342148377116e5a747bd964518df23dc43281bf111d22de1329643120d2176478884886ef0ddc132885d1ef61d3401a8bb5005e016402488b71873207c478c1930a6122de0498d389123064c69f485d9066099401780490062064c6cd4377806a2ed418382651122172c86e87f109a60cd419b911306ee221444c8853293e231a1bbc74d06ee133444181bf109d0dde17d837709da16648bd82d9100e22248d7884c86ef0bec024804b009a234c89e837710b90b6614c82fb0b3245ec31a949f244220143ff885910b60b6442f4891885209947bd82650e9a00d45da96ca8e9b00cc7664531805e00c46cd442984ca3ea434c8531006a2ed434c830704ca30e440a88110f1a425421496430e9a22fa239c035248a3e64469914911dd10a634c88b684cb0994214868108e61b0c44888b7809e22dc4784c39a1da430446448b7916e2bd62619639191922de57a8307006a2ed465b84c1191a05bca1283cb006a22dc61c92b300621b3c3c2910518de232446a85c309c637bc9ba4c6f8b3a43b4aef88110d9a49ec17b813500ee3ffc4374af5806a2ed434084b3190a323426881032c7250941e584bb116f230445b88ad25ca001a448c4290d0211cc3618265009222440c98af5190a31bc25d9639118132160208531996e14c2637c0490326056401a8bb509a258e425984bb116e22b4003942507964b9257ac26508e623c4132842908e61a04361889115ea01240c98c6f1eea0c3c18c8033222a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a8a294c0052239037e00280de89d3001490444e5800a34c2246c0050919129600291b288ff00143114477800a3bf2239c0051e7111660028e6288af00143ec444f800a3982211c0051e2d0a2e002828a881700147474409800a37521f6c0051b910f4e0028d62872700146784377800a3402171c00519310b86002920a85bf001488042d9800a413a15bc005182501ce002807284cb0014a144253800a37f2128c00529290936002925a846b00145314211800a157a0e4c00526e106f6002948a837700149cf4181800a12920b3c0052121052e00290e281ab00148474099800a333204ac0050fc902460028fbe80c700141e94059800a42d200ec005003901560028054809f13846a3404d99ca3432025d3bd09320f3c0034049890a0634272404186160c244d240358b6e3712019cdc31d8e114c767402f8b2649ba002cffb000900967f4869a802358bc096960c800b004401a8005004a223c18a887f11ee429c4098c832d2e31bc0088049009a02642104005804a00140088035005e0b3c04a80590c6e53c414b8091111500be0088035009600940028049009a00bc43d886b10d2013c33f8063062a42ac43c8c9d0a9a3f8410b918519520fb420e402f804a00bc0088035000a0124026863705fe00cc44585bd0c7610744428e49270a22242b084c32ae24b944434035809200d4026814a8067009401980d5216e16cc2e1804111910356161829505fe18dc4ae4033862a0b0c14a82ff0c6e2574853403199922ec2017c011222e009401a81670c6e0bfc0178829062a446c457884104ee2ed441d95df106219e4417402f804a001434c8011005e00c4459895f00661b0c06a888a82cf004488b8025000a1a640178031104a257c01986c301aa21ea0a1c44f1f9900ce01280050d320044019802f0062257c5df818b0d8617dc69285171b3a34f40a28dfe812b013c74b887a812318eca0c404f896e12ec43990e110d9010601a803324f1004e2e2825306a254a2002c095009e001401280630082026400988a9113201644278e492ca6227440890690d9a45ec44f4013811600440098217060219e494c93a321c901060208109115212ec44b404f800a03cc012801100920134187809502864a9c87f8819214e02442108699006a004c04c804f0ff6194430b8fd311a5050e07980250afa21fa04cc213050e17348d14091804a23dc43d8565096e024204ad257000902464718103107500fe079857c800b0014080810301e600947fd803f113a15f4475403f807e22a43dc9659110500fe187803e800b024400280250d321374079802509460424417830f0afa211c04a90ff103257e46594095a54e2092048c049026e064c09b8005004a1a6401780310122128c084833d028502460028137189500160798025005e00c400280911c5e048404a831b0062009401a816708ee026431e869f283a205a0b3c031005e389c7178011004a1a642658f5d0cc238f204cc02511a259ec9414091813200160248005022e02447bf815703250246012816702020c541878882800b0094002809102cf0c544144091800a009434c8091106e042404a833d1efd02560088049009a130c20e4091800a03cc0128095196e20d2002c0f3004a00d4018818102060404183800508fe227423b8095113500160c0810301e600142658025037623aca398888800b0604183800521fe206401280110122429c47195f91f6203544724091a1fe20643ab87ab2cf100160c08307004a00440248033005e00c40268091037606f48e88ed11bf2361c74480e7000a059c78741bd804a18fc14c82e30ade491a0ddc307007f025465b803e81234a9c439403f85be2372012c091004a00440248033005e013403185fd0bd21b04483841d007e56fc33c886711560c2c3fa8880807f009404880630d82241c25b88ed196e00fa0a5cbb50841035601a80330bee56ea048c0250d7e018e0248063002101662f0805905f222a2047cebd056a3c7a02cc2ff0bc1013e01a8033029500fe0088049009a1074013d6391cf100960088049009a009c398803f2d3a00bc02c8011009200d4019802500620134210804f119a207447b81c9108e023c0488193111e062c69f8db31cf606f40dd80d301aa3faa0e4d69d11ee00d401980310fe2223c46e83951d8e37b463782b7066e3dc2027c0110092013435e8420807f32dc0088049009a10740088049009a108401f80110b964d7c4698599009e12dc468934f21c230ec44d80f3040a0b84438404fa6be234c2cc969d11aa230c2df84ef0ce200bc02c803500663b4c7cc8e91009e10249d188070ae20814126800310b100fe008803f006237ec01a8f9908a6138c3d986cd089a5a74024804d0392013c20e41c98092018e0268420809f4d7c239403f889a5a74017805900220124025804d096e00fc3238421083a43748a5935f060e013c03184d9118a385c89e9463113a0b644444063a2960c1c9af85cb0c8e1204aab934f187643843fb847f040a03cc14982e30eae43fc367880b09d204fcb2d8838809f452c183935f0b96191c24086812d3a00d40188ded009e555c9a78c3b21c21fdc23f820501e60a4c171875721fe1b3c40584e90e0245ec0c58838807f12dc01a8031007e37b46fb84e11b665a740088049009a10740279557222d00fe25b969d005e) (ReplayFast.packedGroup 6 0x18dc515404b85ea012c59494611645012e2ce804b23964d4c3be404b879a167425d8243100e1ffc40487830f1a431c80286cf1ffe1c4402582fb082215a48798a96809712ec2ce945d1ffe0f347bb87db0096584c20884e7081e4f7c2df86e917dd1df6307960f148913d668a87111b05009625d80250c16487212bc25701ae0e5427a461b8f36430a309d21b208241e2268c43526f611ec26880e08ae30f342dc85970f061e343e0857107d6464c12294de8a3314bc28c42c9859206341ad460d896a1df2191c32307a203d494a86190c1a184c30d94f28e4b024c13d85b929be1f74392878720a6543a3dcc08b2b8e40fc34ac28704265622290c6950a411de633a83d10fa91dae18482c32a451a9618094a2809f013c6be4487879e121a301c223020a0bc225fcbd7072a315a1b7c63b1fed0c162a6860285eb0dbc25f86a514ce0bd456986472a7203944ab80d7031636bc88b8df085eb0bd435f86a506de2b24327953712ae174c577830515ba12d43b590c30f3613323b5c597079e12d486187b70f061f041f3926f28be0dcc83d8ae48d4b1aec17a44bf85ea0dbc25f86bf0d762bba25fc30505ea1aec2cb82f50d5a0dbc2e98add096a12fc569953712ae2b240c590c30b721edc677878d04ee28648c944bf86de12d42cb82f50d5a1a942e991d70f522b246248bcd09990dbe17a86bf0c8e0dbc1ef841b097e54e43bc818b0ed625323bcc4bb1f46049c740476b92aa252c5db894f184a169c1c68789188d12fe1b7876b15a254dc26784bf12a91dae17a86ad0ed654dc26784bf0ba6252c4a785b90ef11dae1b785d3158216e43b5894d294e2b343bcc5a70f121f7c8c995d7011a09dc948476b8d02062c25f80fd1ce517b686185a70f650dbe1b784bb0b3a0c142f68a15129e0bfc0c58b408bdb1a0468e8ee708cf062c5c3436f85ea174c32386bf294e0dbc5618d1d05fe28421b7c36f0976347493d8adb0fde201a1b7c2ff142a1de42f6436986d20f741b7844a85eb0c1417a84cd0ba6191c35a946323ba191c33d83df09b22acc2458273981e171c13942f58ba6477432386b528c619ec28a82f509b210bc620848b27ce119c23d44bf8976062c8618e730f660bfc2d38a1485eb12fc2e990d905ea58f456942f58c8e518c2e990d905e912fe25f83df0ed61ee43f193a68f7311342e991dd0c8e518c3dc84d8897f0f7c3239463083612fa3dccac91296167425d87b8897f113428a80e50a8e12fa3b5c44d0ba64774323946309b2145407285472ca2106c25fcdf51f220e544a580d714b912b63e387f8860b130418286bb25e2046c25f43058c8e0f7c18284ad099e2b24569876b0d7e1f643f1c52d0a86440c266476ba982255c0c5841b15de02243b587e31eae049473e44ad8ba653dc8ee90dd0d7612b457747d98cce1994896940f0f7e181a360c5bf2a06081420a43058b3a530425d83050d82252c3dcc68114221c04345880519061ef452e46c18976167434084c10e021a0e3458da9100e12043c195b324010c16a608bb705eb253425d859d0d02062c07e8b40810712dc34140118022020c4da830505ea26f4b2289bf0d821ffc7e490c702e6270425b8fef13651b0617a89bd0d8226e49af87e513611b0604189b50022591c922959b136d0c16ae589b685eb263c3f3817313820bd431b8ba50c7e268217ac083136a0044259955f136e12dc3f340839ff626fc0b989c10fb218244db801102e62704b1c89b1049e26ca008c90d02e627043dc89b30106062c86088170d9e0c14360801105e90c1686184b30609020e4d9817313821ee448689bf21822044366833f03161f944d887f109ba020c36182f50ff7445c7bc4083937e4d7c4dc808322f51fc626491d51efe12dc4db47e79ff626fa3f2d1cb0fb318dc4c7417382e626ca265c339229505ce0b989b70996452c86e823513721f644df85990c6a0ce426a938313691f66b1384cb82e626dc4de87d9121a132c8de898e8fb326f42dc8173136e0f443ec84d5184a58b41c689bf081a12dc87787890c1e36fa3ecc9bd02e626dc4da8427131e12f4265d63d137d12f62ca82ff26c905cea608339099624340f081730cf6452c4de80890fb2062c1528e6f08361aa425e9201200614a41fa47d983c2243495f80e5222e044469a44cb83c224344da91d501ca437420d8df101ae26820f0d4c1176d05ce0b98e1b298224320b9c9b713660c1c8a589bd0c8e05cc4da8427215e07820b9c17309aa386c48641e1937e132c0f04173860e452c4de8173136626fc857860f084e43bc98e89b48f93109c72d42f5867e0bd473747b985ea39c23cdcc490f6d1e16186835a8e730be416183090e711df6861900125011d3e88b813489f7165caa187e70d9e1f7c84a827b0b760f3c27d915d0932430c103820b085610b4b0d44878b2e16dc8e286852ad24b0c5d087ab0f0a03bc1da8487031e1264b008b9b0f351d3613b954e8e63096c11c46d389ba38f22d7c71123250c1618285af190d1af60c5830d06b6412c3af4679a0961d020d0d14b0b4a0ce49d385570a860682337c5950cde1f7caa1466f85f622c2328c29705f20c92315c3810039188e14c82da8c2f586c24c45fd80c6302a2f0c27b001d1596077928e800b00143be437f800a0dfa21dc0050875036e00280da8abf001471a4531800a)) (q (ReplayFast.packedGroup 6 0x51463d8ba6817300e462c844918ce13840918bde80af00e462c801f170a048c5ef844718ca112405c40438072316401d8bc3089a114c9118c5c8073010c63284ed09e200e4a244045a7ee4ccc0e24043807213c4276804318d60ecc1bc40438cba31c201cc03b17861dc43b487210dd603c45ef8039075201141d983ab18c231ac62e80431852015c05f80c5174e2e1409f913b048609240eb8c1080af00ec5e184f309de0994acb8c3f28723042021c039076631ac9d18c60807303c45ef87690de61d6c011803b1786015c6328141007202dc02181c3185231846088bd101be065c61f403980461d6c02b8c6500762f0c0148039008e07940cd8c2883cb00ec5e1802900721d6c011804703b6015c63282df18c1066e0f581ed187e198c635414180762f0c0148039027204fc0a08bd1174e31540b58c29016e011c0ef81ed03ca30446358bff0336099c90941c588a634da0e1c0b302322e1202bc0230ed21d6c0788bdf00ae2f440788bdf023a02e62708c6680af1bcc01d8bc3005200e427984f118ee04e4066844d08a61b146348c5d00ae018402d8ba7170a02e497380a502ee31548158c1104ba409c6148c6b016e07b402340f18ed2008c01d8bc3005213cc278812302222e145e8805b019a1b1201dc03b18b213c427784ed01c61134634846108de319462e83b10eed00ee63080e3007631942308c68807703840788bdf007630a46348175069e3152078c3bf22820324070815317a2076c01d8c2909e613bc0ae815b18aa2e9c058824b07ee1bbc38e876d038630440fa83c3187e096c635403b89e613bc63083bf019603c461f81ff17be45049d196e503b631ac608803b18ca096c3e68719038a0ac460d8c54807700ec07141ff81c6318401d8c6509c2319c63883f30b0900ee16f93a303b607e4635803b17fd03c60ff82608077008427784ed007603c43d7877a84c30efc0658c0284bf08040a5425b89de13b40f783b50a7507760f9809881e3119462e802d007200ec1d79434808702dc6308c2903e60b7a01dc4f109de11342328c5d075e0e5a01cc03917be039c5e180ef18ca010c27884ef09da038c977844d088e31743bb8c588073044401c8c3f01e203a46328bc327ba31a201ccbd1007a00ec01c84f309e2049c0918c67170a016c12d8bc301d603340ee8c6484b7048c5c280e1183604dc0ad8c55174e44b4b588c2883bb1b143709411088e31620b7c11117a101ae14385a50b9a1afc8b88f7b274e3ed4803404b87a2109c7994015850e106c7fd961f00961b0c00a806b02de2bc45638aef213a5a442608ada82df3fec09b8287048607745b98b370b860c3c7d48f79218a096c12f816502de20447668d8309ea3a147148fdb045a454c1c38ea50dde52bc38992c883bb04dc14381dd167252b454041dd84c2201c3c1859d0976090cb488fff00ee13d412f825d1ef23b3417d83091ebe08ac09681211d4a3a1471481dd0e364f7a168c5c3082109862ce83ea80d73fec58e8b1f15f22aec18785c3218a20448258a2a802b587c7fd827700d6005440387ff0f823f241308ab1157a1654a6f426184c21654a6f8afd0b6e1772130c40f16420c3c862401580d6587c7fd8137048609dc13082d1081e2c841878f79218a3ea412d825f02ca205476684f51d0a1f04116818d031e00542ef42d18b2a512c9708a21145e1a1ca6f830f0c161844ac287dc84c32af497f8a0e80d7587c7fd82d50fbe1f74366878700d6098456492ff142109863c085972c3e3fec09b824305a209846c187111ffe580425d80fd15b90b461218f5f045e13d4130c08d0dcd01ae7fd961f05aa1f7c3668415195632bc2cb8137048609847bc8591079a1f5c16882d71ebe38a4117810309ea01ac7d445918b2e0c3c1f58b3a882b165c2db85b9081e2b2c1f5c4bb22650b56b0f82772bce575c2db8acb04c22a141848f7884c332c47fd8137048609dc12f82611b0613d4388822f044e3d7c1e582d50fbe575c17d840e85ab32ac2cb86770f020fac25d840f0fae0b54714816f1f51103e2db85b916750e1e12182d505ae3d7c7bc822f04be13d2025d61f1ff60a1c20d813704260a0c14282770ba654dc19b94a72342012c2078b0f157a2c745828afb07a2109c04485b90b36537c2ef859129da14b451682f9070e44243d484150c8e3fd458c9223245d0e1e259850f1fea08ac1c382511ba1166e58e85b9161e109c1e887e10fba1e1c206838d072a2c6451695490a8229d45d78b12881f174c121827705ea103c5928b371656165c25a91d7084e3f443d487110f82575ca4985b50a5a2cd4a688a8304ba0c246b7440f8ba6090c13b83cd0dd22d2c5ae8c8b096a475c2138b6f0f52431c32691110f061e343d884e70b36156c7e88711081e0e34aa4852b0cbe09746af459b879a090c8c9840d0e220e341f58aa50b362da2374c5970b72537c3ef87dd0f021e1c37485af2c011ba659f87f9188e2d641c684e52a91012ea5395372c3e04dc02586e909760bd43cd85b905f638123cdc4bb0f36518417d8b7d1c0a1ffc2b4900521e629ea3cdc4bb05f62df470287ff0ad240148798a788dd354dcb0f80070dd22bdc55884b7084e0bec5be87ff218e401424a877d8ade43cc53546e98b2a537c3ef86cd25c22dfc6708a248097012c55d8b0315f22c3421383d11e66) (q (ReplayFast.packedGroup 6 0x38246a982471ab1098635f936e84bb135c70b914a8447163411182210725096e129860684b3191c0708b950482092e26486128483136486e41ed881652d2058c59507a216e46ab94df2c2e104420684e309ce07b405883af0ac903a632387f70b96168c07441ff85ca1fda0f7c2ed1a1d07ae973826a83cb3c3c7b283511e79076e09181c283af37e476882b51e79074e080813482df008c0b7800e8387085c0e1815b2b0607167fd86c31f51070e10b95830e2e106a0d7c1fd0cfe2b820cbc11d08ad05be1a88f4282b7191c6db937719d608dc867933102b61acc0b7819729a219fc329852b06da19fc0cdcc0f016d065e6758217046e4ddc0ad816f05e604446758217046e4ddc38b958302b605bc0cb8acf035d065e33f81958c6610f4335416f866a0bac979960503fa510ca8c84450269056eab592508283168c1e083c907f904fe81096b3164103c62768639052a4d22074c1092c8200da073c40b2b5d03666c791ba819b43941c485a921a210141e39326809f013c6bf40c586420a6431f946a817318f421392350ffe1a2c2ad8561238902de29592dd0a4902b625a848681573b0c77a82491ae5029631a90468133151c6f6409585f21af2047c6771f0d01e633b948280e70ca47f34067859e406202bc63f00ad014e045805280c31a04380405b83e240ca02bc3211f85014e2648422805700ac27c4047891e0152022ce330c4e0b64333403d8e1e3b043878de5056a3c8a011c047018a011c7af80c9283e02946f080cd0046011401e8f52808b019c0528de1088e3d8c9fb8094807b011c0918d0500b6007c0938f67004602946f080cd1ebe0324033802907c600f43728f69008a3d8c1e2805500f2014c0ed907d01b202e436c40459ebe011c0918d05024e3d9c1f180c900ce02946f0802901d64fdc1d88f550772015403c908a807b0f8c7af8067008e02946f09411287e00f405a8d6d01b23bbc0228f631ed24fdc0b182411ea901167af8047014a37841e280df03ba023a011cf5f008e1bd437180231ec60f1422384451ea63d9c0918d0500b60184a084023814a378407580451ada015c7a983b10dfa1e847af8023077250bc7aa4023814a378407580451ada015c7a983b100461be40238f5f019200a402a807303b61b6a039c047016e018603c8f6880af3d7c0238c75077e015c7b44045808e011405680b6808b01840528de101d61be437886f5019a011c7af80c900524fa412180731dde4e8c7b592bd1d3607e402a83bf07723d4c7aa802306c601142bd86c70a2a3af40ca81d280e702946f080eb0de2011c7af80c926d23af484f8f6b076a07b431480b680cf011c0888f69014a378470e80cd0156019c7a9844d008e02647aa80e70246341402d80e9026e01ca074cf671ec602946f08c2f0dea3d7c37183b900f25042073c127008d026670e80a50156019c7a983631bc203347b1844d008e049c0918f671a0a02641f18c2f0ede30c2055c0671ea6011c22284891ece3da422f8f550222048c70e8d0500b60f8c03c80ab2821019e2238f6900ce34147b1844d008e039c7af80c5077e011c0528de101d631d4066805b185e1bd437c86e30de203a40938c7b1ece35b4aee95da81d3011c0b181651ada3d3c056913b280a092c75e8eef018e07cc77d83bf1ebd039e0238099018b044470e4099826e011c0528de100e70514a118d6c80cf048c023c0731ed202647b184471ea63d7c062804707660eac7b5907f1ea9011e04c8f6300e6399c7af80c5078a01540ed84471ea6008c7b48067014a37840738029008e1d6c07483df28760dd47aa8361281103a604c8f631ebe0f149d78072817302e47aa409980e602647334073814a37847338d05016601cc22284491ec63d4c1d88f5f01d23874066813900b604fc07881411eaa4fdc98d86f48283003ca42814103da077c7b5851f1d7905060528de101ce00a45c583df172a106a078c13f00e611147af8f6308923d4c1d88e671a0a02cc0528de101ce00a406580f108a63d541dc93a3073e06f420e8f6b06c23c7c1ef81ef2d0103c60748e1d1cce02946f08073088a3d8c2248f530762039c078413f81d2387473380a51bc201cc2228f6308923d4c1d880e7089a03c63cc8c7681d30474039ce671ece01cc2708f6280e73da40528c75088e10f47a98f5f078a01cc09b8c7b07ad01ce7b38f5f1a0a0f8c09a8e6718ea51ec6b68e39287e090c372876728763d5422f94850c9201cc97c8d9505d657b205cc0a51bc2111c7a983b31ed6409c331808e80cf02cc0338d04816f048c68240af84fa3d82052cf69014a3d7c0af9116814b029407140ab8dca1d9ca1d40a581c211c4733846102ea3d3c7af834f1dde4e8c332409989c204c47b3405381d2015478f81fb00a5019e05b80af1dde35b403392e7002a4152033c0af1ada019c05b8eef1ebe02ac63a83ef07f609640524095a4463d5203ccc75015a3d7c6b6805782c631ea029ce9b03ea3af41018f6b00a60254007802103b604440918e1d1a0a02d403c86e50e264bb47a980571bc2111c5e08f6280af306c7a7824701c24ae40ad8d6c80874ed4994844a807707e404c4039807231642238c65007231642248c67007613845ef403b81722e140b7804300ae00e462c8c61077e00ec5e1802916ea13cc27880cd00b61b1c37a8c2f026e) (ReplayFast.packedGroup 6 0x2cda370cffb13ed1b6e7fd8b3a8db33fec59046c99ff62dca363cffb15dd1b167fd8b608d873fec5ae46bd9ff62dba35dcffb11f91ace7fd8a0a8d2f3fec52c468d9ff624c2340cffb1479194e7fd8a468c533fec528461b9ff62bea303cffb163918067fd89cc8beb3fec4b145f39ff62c3a2f4cffb14e916a67fd8a2c8b373fec55e45919ff62c622c7cffb1175161e7fd8b528b0b3fec4c0457b9ff627ba2b5cffb165d15967fd8b128a933fec526453b9ff62d1228fcffb15c914567fd8b6489f3503c347841c816b02d48ad422184420b2e21884c1023604bc9a384af225a0b2a27ac7f709e70a6c2af447facfe11fc1ec83db003910e633e843906f5088633087d30d1e3fec32b87f7086213cc9a3849f01fa19f4330865f089253045db922309ea041c088822126b212a43548ccf06ee06941fa8dd084433fec9a3849f01fa0884330865f2a2e106c6e844f5a1c25094a0585790a1d13ce7fd82210d85127e084849e89e30424178422184420424110849fa67e157a110c49f050e127c2e682210cbe51da24fcffb01fa088435f833b1b1e3d1a110c4310d1e503c110874b083908867fd867d0bea17a4278858f093e03f4110855e893f198427986bf222e115c33e85f50bd213c42c784f508be0cf4b208ca1093e3d2a27ac5f50bd213c460244f38bea19f42f484f10b1e1a3c583940f083a069421a91f3053913c634783d5281e1072004c00909d704dc070429f9ff6085c0ed81650d5a1b0c14f958289d3048c8839582897b031c1c844b981ca47ac004449b9ff653620a6c3d1029a1c1c38690951032127430a95c081d303a487044899a3238e46c544878b9a094c145860082db05b464d41cb8b9a0a2c0e544759ff6263406b8aae88e3594cb2c89a488df3fec4fc8aaf17ae2dc222dc27f00590d3617c82c3279643ca16ac63f256d00b6208840d05aa5102014c02d0052116a172d4130c6509960fc92f2809f341c1728265069a0d5c772404d809a1c44027404d809a336a232d40f032511867d186ad1ee907de0fb830288bf13ac4ea831b1dd50ed61da8933061a287a020c04100220c4452e44239ae23aaa20ad18b07fb47dc62040258b8600921c9c18b0725059e1269577021212840b343fba24247ac6ae43f7858227c21f9c5b528ae161a1f7c103284d0fae18b8b8287c70be43c243d79caa17cc79a43c385f203d4186931086db19d41b643c199fa3cd201ac63d00690ed618783b4877311d49b681cf299d01d607f809f00e90ed618d8920875744a434f43998c8238ea1cbc4b701610e4e14c8313084e03d494f87070d2d0e462e9928917f90e1e0bd8ff9182d0de62e1849a86eb0bd4008436d85320c7c213856b2cda109cacc436387a20e54a55938c86c316ec2dc899284cb0b0417b83531a0d02ae13280aa8683174c83642e59a0e3b5c1a4834f1da90b7e4bb8989125e25842ce82ff09721a32006c00d0d910b5e2eb930280a3152402885d1219213a41cc81cf0039065e08d819685ab537c1c894fc856b25540498ac685631e8c8eb403f856a00fc15882d715120b54b148a9e856300fc1588a9305ae2a2416a8e9f153d0ac61588a61127e0b6607a84b705f60d02158c93f05be062c73982b085af0b5c55082d9007f00fc55140e981d2475216cc2d5153e1afc1b082d905ca53040c5893e86c30b5454f85cb05ae2a8425b84bb152629c42988c3a85cb0b5454f85a50b960b64a6084c120523a2a16cc2d5153e452c16b8aa115260b640d0830100460b7e17f8a0485b30b5c550953b066e29f453089a92c2e0bec38295d885af0b54b228a9e85ab0b54551963d05aa2a8c53e82df127e0b5c32685cf15420b6453884bb0c350b6616c8a9314fa0b7c49f8c630e4a26a4a8f82d685b329f424882df127e0b5455182d70b9e0b6426c963d1542318c15982e50e4a298435690a513510b7e15a82d905aa2a8c26a8a8914fa134c5498427097a281216bc2d905aa2a8c54e85b505be134c26a8a7d15262a24044839507a2103467387890a5a425438182d72c2d0b7e49f85d705be0d840c583630e2a175c9aa8e8486c7310416a8aa30c8e0224332436185be175c16a8aa3220e064c0078715017609ec4d485d32b7e37646ee42df927e0b5455186bb1542318c0c58a0505be0bfc5a084b709762a4c538811121c10b7e49f82d515461aec550818b05b21aa435682e515122a7416f84b3096e12ec5498a7121c24d3c53e910b023603f41ca8e5e85cb0b54551938114fa2a4c8de8a0485bf24fc16a8aa303161aec6318aa1140a0bfc5a042d985aa2a8c8b382d90d762a8216cca7d05aa2a8c32382d9127e54e44d4866f2a76298216cc2d9152612dc16a8aa30c8e1654554872514c24a344d442d985aa2a8c323859505b224fc0c5872513524a3453082fb1ce6313c53842d985aa2a8ca5383e5135219bc53042d7896e2a8216ac03f056b3fec55041c9863657e201fc03f14c229f40e48a93213a0ac621d8a70839329f401f8a610d32042415881c914e258e461141c98976472cace88070ffe2024544878d1f921b3c860924f060e072449f403f807e29c415882b4807f00fcb1c8575152500fe34c893f1b8e2a4c01f8c22856b093c53e42b18c6e2812139c64f0cf643748a586bf0916466c139426b8bc617bc2c74267a35a02fc63980a684cb)))) (q (q (ReplayFast.packedGroup 6 0x10f49c28599156e14fc3cf9223176910f62cd863703ca2afc2e1863f171a1a6c2b08599102a2adc3c695b92b610f060f28abf0c7e166c2ca8b8c86974b842cd4347976a1924245837b28350ade2e4859f2b16143c99894e90a89095e2e494e9219a149c9118f28844706fc2e0825683cb088c2e586bf068a079432380e5056e45f407342b795621afc0f28007068a25242aa8543074a13341ca8ded01ae296a0f2c1e5156a0adc1398aba83cb0d1474f8abb03ca1304a264345868a530455a422384462aea1a2c59b068a001c2138ab1096e44243d58809056e2aec11a9245156d0d1626a82b721ba2aea111c2b7156a166c2ca8a0f25fe201c3e082231292529c177d54300210ade2cd84b71126225450792ff100e1ffc404878d0f82431c36780b115610ab60639318853f19ac110866483cb07941568375053d07962eb81e512950ab61ea82ad056e2ac20f2cbb703c90ade12185d71e4a0ab43bd84bb176e2b0404482b709421ed215bc58106725892156c3db048602a42eb8f2503ca024c2678d8083cb3c941ea83db03ca1d9c003894d09760bd41ba8093015236042508d7e83cb0f540f2837512920a7e1ea82238b36296c189818b2602283a0f2c0891e4a0f6c12180a901ca07b404981e483db1c1c49a901d124107966c08d291afa12842299201244635e20e0d35d0a3d032652486c50c6e0bfc0648b5f25fe201439d80c1153503260e086c5019210ec588859d05fe18dc343880510161cec3b28a9b03af0b0c96d8359035209dc35241c181920c1c88a897a82c3201439d80c0819303241618a9a81931b1417f86370192158c34388050e762b7c14b82aa81932b7c14b86c505fe18dc21194af0ea643fc405868722f616745aa8b110e760ab2060c2952a2502ee36b8f74807700ec06480c7038219840b080bb068a0d1c76d40bb82c20bdc01d81c1088a075c0ee81ed088e030406483ff0cc202ec0638111032203940f282f70dae1c7c6f382ff05f20a7c2cd41618076070422281d703ba07b422380c101920ffc32e80c7024a3d6470f8c45011205820ebc1c100760adc0f681c1088e00ec06080c9088a0ffc3308c4501121ab40eb80c70192049467941ed807607042228661088e031c06080c9253a0f041a8834b03da032411182b78d7e064426f4223988a1ab40f8c1251e8d07b601d8445088e03040648d1083bb0444a0b41c1807603240c8812502221114060844707fe10f40638f89038211b427441c18046070426f808903af4a2c30341c1804612ac7d2871f05fe0be40ed859a82df11d437941578b9607b201dc123022204940c98157088e10f4247804702de1954330865d038219ec35f94c1007608dc0f882e529ea0bc41dd82228077049c223812302ae5abc1ff80890076077428880e313da219a0e0c16f0caa123c0918111024a055c622840b087a08dc7e395830b160b920b7c123022204940ab81c103ae011c247816f004606f402282ef0a420a0c52b8f8283af055c09281270246070401184d70397093407e41c1891e191c35a82b719d5058658684b70c0d055e09281570382123c20541578382064c0b290dd024633ac223819302ae049c09181c102c2075c1e293ef281a011c03181cb267e0cea0ebc25328ed07060c9815702ca53dc091812703260594b54844703823114330808926460ffc68884bd161a181c5398cfb096e075a25ec3ff1a222c3430384b703c907060c981650382048c0b78055078a3ea20b7d3e102dd0706093812310f207040c98165097a47720e0c193067610240e0801490f3064c0ab8165066a31140e1912d008a3f82237c6f308de1b6a2bbc5770b1608e2439c2952b4121c608080e302f50ef61de864b1bf6199474596b72746003c1a78f8102ea3a321decdfb02be3e9406483bc8a371dec02087010df2146c386486f8d8e2b1c5688adb0c6a16649c1486d8d8e0a64375486b8d86181c37786e319161af2434c2f51575219e54b8a73007e2a348c086ea844f17ac11348658ce249ca16fcffb05bd1a467fd8690881f3fec20745219ff614822d0cffb0b4103f67fd80fc90c73fec7e248619ff62eb242fcffb2b9121767fd8bea80cf3fec033485b9ff63d7242ccffb2991214e7fd914e90a33fec773484f9ff63832426cffb185921267fd8cdc908f3fec695413f9ff604fa38fcffb0e3d1b5e7fd86d6908b3fec67148439ff6318a0b4cffb02d121067fd95fa90773fecae648399ff656f241bcffb29d920d67fd94e290673feca7248319ff64652417cffb231d20a67fd91a0904b3fec8cc481f9ff644da40ecffb22a1206e7fd88448fe33fec42147ef9ff624123f3cffb10c51f967fd88e88fc73fec47347d99ff623ea3ebcffb16d91f567fd89028fa73fec45e47cd9ff62a9a3e3cffb14cd1ebe7fd8a988f473fec54747a19ff627a23cdcffb13e91e667fd899c8f0b3fec4b947819ff627823bdcffb15911dde7fd8b248ee33fec4b6476f9ff628d23b6cffb12351da67fd89448ecf3fec569475b9ff628723a5cffb12f11c867fd8adc8e3b3fec59f471b9ff62d6238ccffb14a91c4e7fd898c8e1f3fec4d6470d9ff62a0a383cffb12ad1c0e7fd89868e033fec59a46fd9ff6262237ccffb13b11bd67fd8b488de73fec5a746f19ff62bca377cffb16951bae7fd8aaa8dd33fec5b446e39ff6) (ReplayFast.packedGroup 6 0xbdc007835526ee3cb47424013814a04fc24f400b838611d41c282ff05ee0754a8e8101267e169421d91151fc20c1c149820d193a428c1b99175088a11e4512871f132227f45108a290016425c0d5924d037e204c3958c83002511e623a82ff0b3a12ec83a8a0314622794828945c888b0bfc0e18475019228bc4cf8a37027e2834529859d0d36190c0df87410f665874273420d88764b7c03b80a5145e28dc527813f0b3a2e448418ffe814b08346e68a03132a290425d80a4841b41d45c78a2713fa166482641d5870a0bdc10b82fb032607520f7d519201107560ea81c308ea0bdc0f78661041a0a1c369420d870a070c6cf9009070a07540f7866105ee085c17d81c31b96013c146804683df0e140e182f703de115c10681971b3d0836098949883df0bdc1c284750386137432581ef041a0384252420d85ee0464a4c41efa012038496541d585ee0e1423a81c303de11e410b82fb0b4a19fc0238b95088a4cfc6cf81d5050e17341064479851a45346b44445888a0a341439009059a38ca222c2170232560a17dc28f1e7d07be28785a51b3240a20e1c385038611d486e914b066a10ec13984d88387170417d84b3070a11d417f82f70876070c6e68929140629140c5831308f220044ca8a4129ba0ccc2a8811703de4cac73441c385f60e1410b85c105fe0bdc0e18445023a0bc2222c43b06664c0c9959107023a0ccc0709303225a10ec32385ed2a66111479b866b06a6079c5bd8923170e249a0e1c2f703de070c2f6c6470d5a171a0f7c21705e2047c08b81ef009d070e09881c28b8354ec1c242fb870a54ec17d450fa20e076a17dc38508760bfc2e084b705f624bc2f68a2a89431ecc86142fb870a10ec2e084b705fe0bec6ec879f1042208c49184a10a1e0ccc27d89088a1f10ec17b92b51c8e1dd497a850e894310ec4918185222e03845c39691094254cc08886ad1f8d1e7e1c2843b0b8212dc10b82ff05ee062c34989fd062639ac070879f02220bc23cfc5c1031612dc17f869313fa0c4c7358dd90c8e1e7c35695332716001a3cfc4650cd111862308fa48d2712dc2f645c1870a11d417f8dcd1252280c52284bb03160c4c7358479222e26541998f748b4f0c5418d891e893f28fc0648a4f183e283223ac38505ee127a1c2c3851a06165417d82ff0b4e28421c2c2fb05fe11d417b85c10a421a4c50795510022594c40886cd2c8e330c1c2840b00a51a4e2e0852105f60bfc23a9075062a27ea2e0c2fb05fe28442d38599046a330a2d3c2fb05fe11d425b909b2d82170450d86932706284cb1485a68d2708d41e045c18d26170234dc4b7212a1b34b1991088d270bec17f8475096e0bdc91d85952d821a4ca6f87df212a1b34884860f2b551a4e13b827b00220dd4aa783448b4f0bec17f847505ee24849f185c1143612dc27387b70f661e342d38fb7141e554400845c185f60bfc9f1892108ea12dc17b85b90b2a1c94677801106ea1d341a5459b932626543cc8e49133d162e09b8c4501ca36f2293c52d0a4d156690292231549151632085188a6757dc2064527a6fa472a288d04b10220bf496a90f91fbd13a610b85ab0aa64174a5044af8652035cb5e90e685bf0c745ec8622858b12dc7c042b7a076133214ed0950d9a020a0f8c53f056d036e8a5803c817715bc016403d8d26191cb1280bb06061bf40f893810fee0394149803d097625849a7906921c207dc4aa892f12fe03cc31b859910a2488201ec647060619ec06d81f10fee088401e81a38346157c8ed41f18dfa25dc25b892f05fe18dc0d2d52d0181036e37e84b30982132426c897712c2113460785a705261ecc273818d031e036c17f892e81b71bf44b089771eee20f441f927b100e1e0cb09928f058a0b7a05dc0bb0862191c3fb8dd90d2619ec26081f1049a036c42891b5053a476c5ee81a5298e382c7a341f188621304092811b095e11fc2c68f2507b6476c02f94c71c1502ee6ec96250cf61364607842f0176036c14d82e281b7132442891b50896036c8ed81a5298e0fd470581c783e2017a05dd62509b210bc33d8c0f1bb2191c20d84e910a246d41bd83dd017604cc7a381c71c15143e8968cd2838f46d410991db298d02ee20d80bb1c1603848e781c689d319ecb1284d9181e191c6ec869309d2038418090790cd6503c34781bd284253443099041026214ca274c41b085e191c32f80e120f20d9c574844b0266334a25ec6190ae10e461c88cea83df0c049f081ee84471bbc18186fd0dc21b8c11186bc829303940a444ad897612dc53744ab8f9a1ebc3c5870c894354ec493447580c22852236c18b0b3a12ec17d8b40887b12b483043c18c6e18d450b438180c61012106c20d2b7d0d2e0da8a5a837714b414f41b583ca2afc1a584cd0b3643b440886cd141e18dc0da84b325c21a220dac1e5157e2ac41a584cd0b3643b41e08ab7087a06cc2d588150f8211b47fa8381036a2aec2ca8b99156a06ec1f641b595620f0455b81e5157e0d2c26690ed102a1f04236843d036a406c3c68475000e423400885cd050e56fc046855888eb122c166895288db166c296854d1aae2aea21ec1e5157e2ac41a584cd0b3643b440a87c107822adc99c852d1aae302455d43c18b3616640f28abf156218fc31a92e117190d2e558834b0b36283c31b83c11576079455f85c30c7e)) (q (ReplayFast.packedGroup 6 0xbf4007824700650bf6896866884f3058c95f4149808210543239037229644449f983a7074a4c5400d866d299a4c0c27e40e9862e3dc2020c41504f2022432386b50b6640dc88880e9002201040a49233028505263cd899905fa48cc674414399ce45a440740418c8e40dc074841504f2022488885470082038c09ed1e91ee103a620a864701d254ec35b40e9882a191c81b927d09a603a4015810901ca04f2074c0e904f21654323927d09a6124420a80890d6a16042c190372222052425182f105ee03943458547028604f440295a3122e219448541499f4a52142348f2a81d312cc074413d82924afc09e42798c8e40dc93e914b222227cc4eb835309a609e448c8011098e03a21a9c6e113ce12dc1cc92a3179109e632390370d6a452c4eb911113e60e5437084150ae649f426989191cfe11b47b889cb0986200a0afd0c7016104f68e091eb0279037608880dd1cde0d4c8968f2681bb037417b8d9502b31fec73740dd8aa6037417b8d951cde06447c181371a12007c2748f7d001e05640b1815f1c4611ac6ba8edf1bd21c44075827909fa02d41d490308aa70bdc6ca81231cdd037606e8f268a4f0be4008421d8b5212d432941d18de6074410e878083a31bcc34087a30c7e171412188611026320c5d881d10de908763d181012a3a0874a5e833105ee0a4c34082c30f46144c85b85c30eed144e18a88131032320c3b2952906b206e413b90da83a304042e48fe10602377c313829b22da50540e84443888608ac289450d8c4a5972086c10d08fd13ee8a18cbd1886320437844e9891600ea265c69105f20d2a24fc02b0e250b1e6db804e832f002c011400589823b2c08d800481cf04440cb402b893e0b1c3e080e7005620d437e85df0a5a1db42dd95d721ca17d224fc0e7005620d416387c10dfa1db42dd85850b261772163c2c70e0e127c252c4c10602093224fc2c70e0e127c21d86d6893f1d2c16380e70dfa00ac3b687f11036127c27d85f4893f0b1c21d8706858f1d54015876d27f21a32134c6450dbd090694782c7055500ae07385d304d21da42e980e7007a12943c2864501ce1bf40448307048217d40ff87070532174c20d802b0e96127c381864d18921d1414f852d2c961f743c38c47071a14ac0dc82bb057e0b0422986690d5a3e7a252c0e703fe1bf438385d3048210bc32785f50cee1da433d8c0f176e1b5c428868d236a0dec1ee91cf0b0a13b431c85710e7a0302015c6fd0c8a1c1c14c8597084e0f3c25a91d7170e3f443d487a70f5a431c0c688510f06320c3b287b10d1a1fac1f3916509c60b0c1d8802b06b10906120878501ce174c01e84150d5a2baa134c333007909061208c4f0e95090626480e70dfa1a34248844d0112174c121867b0ed20b0c26c80db011616c41208a3908ca3cda120d30d04d20b3467f40e781ce090407381aa81d3042423f40e781ce191c74f86bf214a1e140ff87690eda1fdc776868d22ea40ec38140e781d2039c2528785099e1304a7b88510222046c73244a581ce17d435f81ff093e2e5438140e783fe3a7c3c285f5079a172c35f848f01ce14b42a18ce70e05127e881852d0c8e0a7a23cd5d1102a55fa222c00b2d0907162eb81c483ff1dc423c81ff0216259c228896f088a137c39791d50976256a228c49f1249042e0ff847908a21dc425284cb099e4754085895b122212ec8df44cb83fe25bc2db84a50ee207fc2ca847908a2192c245934f053e149c4ad44a5924a111424fc1ff0bae11443b88939203a244419985d3007911160ff84790ee225a425b95ab0ffe3f244b790b9127107fe228867f03fe303c14d893912d61dc42af8969035612dc4b78315068107fe4b584510ee2002c222864722961afc86e802303fe385a222c7710016259c23c896f0c1225a42228315127111e63b88637124911d62e980da88a311d44b7894b0ee21144488866f099625aa228c47512de191c23c89670ee2252c49c83090c8a127c49286370586412cb05855d0e8225a495b8439189e114422a83a712b6130425d8f991e5e19847c9449f88ea25bc23c85d30c8e24944b389390c8a252c18487710c6e412cb05874112d2459421c81b9016d11e623a896f124a1dc431b800b176e25a4041873f018224e223ac94b0ee215d44b4857d01e643844ad94ad1271111634c877112ce137c31e91d50d3e256c408859d17010e16005829d0aea20443dd434180160a7472142ff8b9e036a12cc4c11db108b62ce84bb1b25083640588191fbd020e3d6880b0105069e00581a682ab5374085833306820554a3c940f009d069e0d3926683ab063c27341c3801634720d5c2730d7e122c12c41a7a17e5a3a009c5ab042e0a6c17681b3034e1cc4804400b870a10ec0058475070a0bfc00980f3020208342d38113035638c483a8a2a83570bfc23a8113070a004c080820d00160752009c1c30016311423a838505ee004c10681ab0dae105426f850f0b1508360e1847505fe03245178693126506ae009800b08ea0bfc0d581d5948a314449441ab870a004c7e3830700160bfc83a8a2b18a2248a009c1c3001631141c2801305ee4454052800f06aa06ac0b281da835735a47798e84814b44b48c5401385ee0e14a8e81c30016311423a82ff222a3f8418382930c4e004c2d585530a1a467c2748251014a08b42e38134814b) (q (ReplayFast.packedGroup 6 0x48408a848b1dc106060a286c701320c3c18586c92a6e1b82038c11b03160514363830d026e026404881111cda39745f28181082a1aa403885b1083639a20a2c2010222080433f8099028a0bac60741458e321bac16181450dfa0c4c0c580991cda394442e868f281e1054210866100bd080621d82010dc63f1c19986e1028a1bf404886c30c0e12d437642019f8e0c1c0a286fd0316024436186c90d0a1b3c21d8607096a139a0a2c099028a13540becc45082905160a2953b1889051604c86eb1d061b2418a863f2cb2204c6418719256e0344a99413b85f247b2078c0d1028a11ec21287a481230244079817d0d921b8c2e180f10dfa0c0c196900d10223f6c09d86c71412060636486fd06060cb419e80dd988a037209dc109012308040be86c901e21bf409d885d01220bdc181818b1c8a1c6209dc17d0d921b8c2e180f10dfa0c0c80688150f1a04ec0c086e0827705f436480f10dfa1b1c193813b067a3114711413b82fa1b2404c86e30b8603c437e8303201a205c3678813190620543c6863f10da1b1c19384352482181c8c9813b028a0afc0dc82230b1a16041ed94f8844705f407891fb28a108060be86c90dc6170c07886fd0606403440a878d013210d48ec860726ea0e348d88b068303308c8e3860682fb03c45db809881e3572c04cc6eb01e2026437e817d2a761b220bec0f10dde05f436181810dc20cac4f5843b0c0d060607880990dfa0cc40be8699188a0c5426b8f8282fb03c404c86fd02530c04260847681e303c436486ef0252181c363832101321bf43719607102a20443c690950ff2475c35e86c30c92040c2609425027b1fdc8ed8f1a825303c436486ef0d8e026437e8129247a1ba4b1c86c3084e140438c412986421af4b1c86c318fe1b8a078c6e30dde1b1c18486770c8a1c6417c82c302521b0c21383d101e204f4374815f19064adc8b284530906121418487d90d7605f4b0b87ad21fe1d948bb960282fb0f4427084b506b6181c3b1923d0f1a1af42df840c82bf1d843d395fd092904f621384ed0c721b7439b80c081e31bbc36184270c8e1c6436383090cee191409e85cf0bfe1ba492a80f10f2648a209ec0990dfa1b8c36183d10dde109c363867710da191435e886b09de1f2c1ca8c190dc210a429685d3066e1e5c3c990e50d821fb427f86e882530264a6086fc813304dc09e86c901321b1c094818b029318bc38c4099826e04f436486ef01ae026419980e5026e0c4c0c58da50e320b0c2328dd2813304f436480990dde04dc06b86e10652052435e81bf031605f40af8dbb0d5a41bc95a417d826e03920a4c6e1065204f436480990dde035c0a4415f9b5e0546180850e8293173c3708647026e1b8c0728093029234b405494c5003202da0a4c1370d5a13642638d2323d611fa04cc6ef026e04f436480d701324294370832903161b8c11180930b9e48e40a884d90e121e348e38c210c0d04f637787190c8a1ef46418813297504a637e80f50d8603cc181831f059e1bbc06b809921c253dc072841b2af102663238099247213642e786470fee4f5409481a30a5504a621c839e81331bf437183030dde035c35e839501ca0262074d2bf0971030e982841b264e1c5a05ec6990016127a004c5ad001201ce2178c250916410408e844a801301cc004914b02fe54dc82a8e07072202f467540738012038c0be4009a296589403980090d32127c2c185cb0ba60bc448c89550616002c7a5407380121a6424f962500e6030c019866100163c7473240c3801207fc34c849f0b2a201c3e094df04ee00cc330800b058e39941fc8f5a80e7013c2e9930519a5010631e87a2801b0ebc00640338066105432386b50b6640dc8a58073001e4c140949319055a010406180e9027a04dcb5b8f791a2a360c2598e850692008c702871106020c2c3b3413d827a03941fd413d8f0a5adc00584b31c0903a681b89df1ef203a418b89708253191c81b914b00e6003c0198415011203a40728971220e0fea039c033082a191c93e9037229658ac0398089025101ce019914b082a191c81b927d00e604a64ef80e912e20c5c049818b1cde09e46ba40e98dde002c011903713be511c59e808321fe0c0451d93f915a101ce01984150c8e40dc13d878110aa215c2ca800b00e6511c4ee84b70d362df43c487b30fbe057c3ff4073882a00cc32390370f02002c01186b7059619a2020c0bd263100ce019864700e6511c8888415077602242408129008240dc8a580e9027a0e547b88ec723ea06fc1cc84b7095504f65408311248503a63fe84c50ccd01ce20a86470d6e01cc01180fd00e6105432386b70d6a160c2784073882a02240948041229601cc07481ff125e40ec18140e9a4fa105432386b70302022435a85812296131c9164073a22210541dd8089025201048a580e900e607fc185847c80e7452c0208129082a022488883bb01d20bdc039830281d32b1c4aa839501d104a6323911122961054019808916661af493e9037001604a4274813d16ae134c07283fb130904f635e8b7f1a3a166458b90e516c504a6888914b082a00cc04486bd0016008c24086470d6a16042b990370cc604f40078c3518665abc094822d08022c5a09ec3c90d7a002c01193a30402416c88f840108865a4458b40338292191c0208415206e444493280e3027a) (ReplayFast.packedGroup 6 0x8c05e930308764cac6cd41b58602076a0c0c313255505f614b834c80c30be40304167adc2365a0a4c00b17c50516089821c828316fc1b14121878a050208ac6271dd9042e0058848818b002c5d540c38602059a05cc00b14d902460058b7c80e30be43b54061862a3aa2004c0910012018403884b7053a1282047c4b70681018e14c82688013018c04780b909aa54dc03080710012275c1e8953b001626ac008829d01061e2487f90f3184a15a4adc400980c6023c05c800905ee0184038953b0186299454087051ca643fc04140c380c6023c05c800905ee01c406188a511462b1c085859d0b3203141a2410b80e201841e884b726ca1a2c216842b100e1ffca4490c7040e082c30b40c385ee082487990ff101601c4a4f831100c212dc3fa927b0229002621784d52a6e00242458c2507360e7429480c300e2002c7ad40098012042c0b884d52a6e19ec0388c0f20de002c7ad93051ad5042e26a9532801310bc26a93d70012122c75a8c248173018c05c8c45231502e60318c4507f9023e18181ff00e201840318091011e0c1c04190ff0e7e02e44aa86230ac64d9430780c1125d02e603180610122023c2488301004610ec5e39138811f01c403080830e92042c724898b060600f417f85d3130a24640df864306224594497406380c201c4047897100c6262c3048637125d018e0478971017225540388061084e02f468e896100c625fc31a855d060502e60478971017201c42ce843b12c102e6181807100c212dc2138671001634743458961100a018c4bf8baf125d023e05c953b011d02e60308071096e02e446c88d716462b44005870501061cfc87f87650242167493d8f771ce64d94403818d031e183c3c19613048228ea090c07100c21c140058e5313be001c0388063168618d400585b10116084c51d876b151902e60478061092201c40058d1d017221bc0f280c580c62b8a05cc06100e2002c68e842701722be40318b2d0c6a157454040b980e201840058d1d009601c431a86370229023e0308071096e023c5a68341062a2a32047c06100e2070c0308071096e023c31a80c5001602e2062cb1f00c62daa047c06100e212dc7e78b1f0992023c21d8af0811f01c40308fcf00161a244028c45197e109c0478aac80c3051403080c5024204dc030814502920372090c12100c205141f2807102e7002c62281618602008a090c12100e2002c0a28061018a262cb2c88110d9a45ec4bf80632776258206ec10904b1031632384f480c3052409080c502e60184121833901ba05844b882ff08a21f2c4c2416181ba031403081f702420a640a480710016394c0c587530eae40147508c830e161d741ae84af14750376062812100c2090c19c81f702922b444aa82b501ae062c0728da5217a09e46914061818a04840fb8173028a0524038806115a22554008800b10d2438403180f315c64aac931917a80c30314090814900e201844b8818b1d4228ea030c173028a0314038806101ba24bc4cd85d30316316c7398a2a81bb0514038806102e60484062863702fa03744b08161239505f6090864501ae0b0c0388121053203140fb8679057905ce0628f09067a31140a484df1f0503160488145024201c42609639298231140be817300e253c406284bb145505f620d80712d222c7a0b9ca1b0c6e0524090807115a22bc40da86450b3a2e34563414580e2002c0b98adb02fa25dca9d812116be0c545af8149167a01c45228637028a1ffc7e490d682e705cc5af822303c105ce1118201059e05f44bb8149167a048403886710c8e2ca40c081730f12201c3ff90051cea188c19b85d3040a158c2b4856f04ea1b04046927716ad088e1848120840304840a481b9167a19140c0874122ca29120f0c1210532052459e86452b0e05ca0bec17d012205ca0bec149024220146418b3d0f7a29120a4c12100e205f40a489770016291431b82c32ce205120a4c17d04022d7c0908071001607844f390ad10221b340a441e1ac3e0782100d53b03c301c4005817d03c2048403881730ffe202c80287651cea54dc4bb968f148907860be8adb02fa2d7c090807129e229120bec1e102f904860908a96828b01c48bd868716a216740a2418180e2412c522417380e205268bd93bb16a205160318b0c82430c0ca608071098258e4622841b2d2229ca08aca2b00c6292a06ec07112aa0a5c31b800b21c2018c079897f0b3248846278e7f02e60c5c4aa4091801601c2031cfe30366018c26480cc80e301c437e818b0dd6024436181450d8e03d40a44099891610bc325921b195a04c45d4407181ba1c6404886c3022a1b8c0a286c700e21bac04c95370dc245dc3a98c830eaa1e3443684d5060e0b0ca998c2501a20e3465c90cb057104563648071060e05143638099089a1bac436910f0c7e0c942b6881119063f6ca8390f30e3215a47229697256e098c0c78c7703be1cca038c1450d8e0244361807101ba045437e830d01ea062c70181251c31045608a809903024f5c35e848b085e0264a9b86e109aa0514a9f94d7071a0344375886d0a39045606e81450d8e02643648c45061e008c24581251ef23acc20d84c91f0103760a286c705f21c62038c09900e21bf40c0811501ba13549eb8072822b01c437e818101e6051436380910d86026408a84d50d920de437141159e96))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac949447b83d608ea23bc5e9058616a223ac7670a3e1d6c27b87c688e3194c16187ae83970bdc26081ca88db124425b84dd1f6111ae01e81e08013570c0044469a406002201ec5d7007911962eb932488b3144c00441ab835600220e8c1d10011089e11380088723175c1c841f183e2002212bc2570011055e0ab800888a71a9c0044347868e002217dc2fb0011075e0eb800888a32f9c004444f890e002212ec25d001109ce139800884d709ac00440cd8bae0332137c26f00110486090800884c30984004425b84b60022133c267001101ae035800888871a940044439ab1200220d0c1a1001110de3dc8008886b1a5400444299bbe00221bfc5d706fd10866b080088837436c00444199a26002220bcf7b0011102e2f38008860b0c140044407ab060022200cb9500110ff672c800882cf175c0b343fb8bae3bca1fcce1f00110f9675d80088793393c00443bb8bae3c921dccedd00110ebe6c88008874f4fb400443a5a24600221cecca900110e6e7808008873311640044363889e00221aec53900110a2e145800886a7102c004434d9d3e00221a4cdb100110d162eb8714868332240044335986e0022199cc0900110cbe5cb8008865b148c004425384a60022195cbb500110ca6aff8008862f51bc0044303a1be002217ed39700110bce9d3800885e352640044235846a0022176d4e900110bae8a6800885d3571c00442e798e60022171cc6d00110b862eb88348597175c41942bf9856002215ad4a300110abea468008855b43740044291a6be0022147c5d726090a362eb911e851332740044287a296002213cd171001109d68ba800884d318840044247a24a0022120c53f001108ce2a68008845b175c62242238a86002210ec6bf001108462fc8008841717dc00442078be20022100c5ef001107de2f5800883cf178c00441e58b9a00220f0c5cb0011070e2e48008837f169400441a78b4600220b9c59f0011056e2ab800882ab155400441538bae17520a0c5d70521047e1478008823b0a1c004411788320022074c28d001102f614480088143105c00440738c0a0022026c0e9065d010e26e8436804b01cc0128481020204dc02184c129ee11fc23b812f02ee059402640438876010c02781010016480c423859b24ce201c3ff87831f92028405e859d28ba3ffc1b98077193a169496f40bd88e2276a050c9a32cb2273a039c43b0086013c01284810016480c27c81ef0cfe0f1c2fb85570a9a4e8c12880230cd230d4173850d28161792012c04f00e6028421d8993004a2642050c129009e18dc0058043222a10ec1838847041a0d0439f876503ae269a039c0432406013c4cf8637087648744e7404fa22a0cd4621870f060e010c0808fe108761e6414986270c62180416188390df24304897881501a21e349ba838d176a2104245847a808744541808009008616dc01e8307188a008c0cb870f271210ec40a88170c021f0436795d706aa013c8fd8476809f211c2734043807a05cc621403daa76010c0a09303094a09dc21d803d001201cc1839107108e4cac0278699093e02f408e81fe809f062c1528e80803b0a6c00e4043894a05040a9953b042e0c04027804302aa1ab4050823726ee047ca21811725e60bca08fc3010876054c0aa804f0d5a008c007830708360d5415240a18256047c05080e112bd0556180813102b5010e180804f001210ec01e953b0c8e1a6424f890f122a02f40e1819712261ab4000842f055e056c0218f5a82a70c04027803d0876211c0a980230d5a3d920a9c03d0876211c0a98301009e0c1ca9d9667222e11820a9c03d0876211c1aa8301009e003c3568f0e82a316545bb4141866601ca08ec5b91c0901ce180804f807a191c0278137258203cc10b9251296201cc35c811d028213640aa91e3050a09d4301823309ca0ee20a0c847028205444d381a70f4105460c581510c02443487b41518d26069c4d141418f322654349899080e700242e9818b00e61e644ca859500162dda039c5d30012062c03989a716f21e82039c5d30b9e03cc00481510f361be401981410d5201cc3c04151896e46f40d389a4809f10ec027411d85da0b8a027c04f2a7602f2027d2c1009e3bcc7ad80330d520472027c04f2582106c0a98cd2809f06fc0c1815103e64b040809443009d06fe01e816b02024b020b5c4751215054617690451142047608080da807b1a6400485bb007a09dca9d81bf021210ec0a8803d04864c0c08e843b265654ec0df947501c2441c03f411d848600f4a9d81bf02d61ab48838009260a04746ec8a38837f00f4121953b01c205ac8838301260609dc00485bb0d323f847e3912d08761ab410881bf16f6054605e86d702a106fe0f380012a310546702849e807b002413d816b007a06fc0f086ad026e05420f0c16b037e1ab401e813704860784203853d1b1a3c1a0f0c4eb007906fe01e8137037e07840708be883c306fc01e8137048603848f58cd6837f00f409b8243257e00f409b80e10222347a01ec16b037e54ec00485bb017a00f43568e05096e078480e8bbb127907865dd8928807b06fca9d816b017a00242dd803d0d520b840a48e050c6e12dc49441bf8d3254ec24f416b82d6459c004416b801205ac13d800f225a462c8968009011238cc7f0416b848600242f0803302d60cd407092b105d2) (ReplayFast.packedGroup 6 0xffc147816d2a7102460d9854910ee10ec50b88750cde265c17f8a41096e024440387ff10121e343e090c70d9e02c451942ff887658e4218924123aa4964627837f076a445c929842509bd06ce264808b0b623f8c1c481b307010bf601e822c85c31c7495687ae850f16dc545958084af359c6908d411b4509260fe8bd483ff1ab401141ed9d0a360c6fa8e291c82454a0d2cac30cde274a0d0c34b0cde270a0b0c5b101161324285916a802704240df8d9f01860b9a001c1ed03fe0874143800300260ce40d082430349004e00981ed03fe002c10e816083ff0b840ff824904ae004c31b831503da002c106873f0eca075a12bc2e103fe092400981ed062a023c49482fd05fe0374260892d0916254ca10825685ff0b840ff831503da004c005931f018a204449586cd05224eec49142fd83da004c1118233125a0314495424983da09220ffc003126a07b417e828905220dcc009800b126e16749dd84bb100e1e0ca2e81fe85fb0b84009800b007e0bf449e8e4903fd0bf633f8013001645ec3ff8fc909e6004c48f8637181e24ec84286090b7a24f44a086490fed0b864a38013126618dc001895903da002c170898322f62014405873b0eca4b6c0d4844303ae0474a6142e192660b0c14a80130c6e07b40058333052206a44b282a92a56472a0f6c1ed007a08b4009800b00460c040f6c0130b2a000c00589210c6e07b44ac822d0b6e2ee44a68013001631042968ce883db000c0f6837506960044009892125fe202436787ff218e201c3e0878d105620b4627894f072e07fa0f6c00303d9092612487ff1f92000cb2c89348493004c001800b22f64eec4a88291069506961ba8011189e0d2a0b5c18d005901ae18785108007004c005824900d658243c4816b00061a243578807100a1ffc3c1873b200a43cc2b18569034a07ac4848c4f124607fc2d78ffe83d7002c06041a5802601ac124800302d658243ef87b30f1207acb0581a5124e0b8441088230026002c34487ff218e0bf2170c2cf05c1069603580130492000c00581a485fb02c40ff41eb8026002c34488050e76030449440038026092403596090ebe0b3c00581eb0672084c00184b70dae24a42d8808b00e21cdc39d9005100a4c848794003859e07ac19c816b189e084c009824900d658243c4875f0e820a64184800b0976248c16181ff06b209dc5db80070c8a15748b282bd2cea06e422a9119000507ae259816b0026092403596090f8a12dc25d81eb1252248cac88c4f05fe2fd20f5c01302d601ac1618eb9050d05ae009824900d6002c576893302d625d4b0580c908a645ec9a982fd0b3a07aa229c2c3053256920b5c06b0612004c12496090ebe002c57689331ffa0614167833d02d61096325848b09820a7c02f8415045a082a0b5c4dd15d501ae1678013123e01ac22f8511128d01ae167806b127605ac170c34d05c105ae48f8297104e0924009800b0b2a4bfc33788070ffe202c0ff816b0f1a1f0480287650b720c1ca6f922101b752bc13f856f059200b2035c91f002601ac2ca92ff100e1ffc0ff878d0f8240142dc93f9121605ac2e98307295e15bca7e852d081a0e341ca947d128101ae12482cf03c207fc06d83390026012c49e8c4f00d50bf6009800b007e2bb44c142e1843a0682124c249002618dc31a860f001624a449582e1126608d42ca936503fd0b862ba80128493004c31b863505c2092448f892b20d252b449142e1802618dc31a800b1256191c8348235124616546ec8bb709760a7c493868b0a82201c496920f03fd0926a2c801283d741a44b240058862001202cc0590c56112a015c9f104b1004e00985850ed200ac346849f0c7e19cc92a8811049100ae34681eb0ed21874307802b093e0b8432586490f0a1c0c3e480dd0e950b86212867f0056127c18a863f0c660a6c2af874b084e1e1434f881319064adc06884dd2a65092624f90b70b8607fa009c45305c207ac346802b0ed2127c18a863f0876004c2fa81ff0b8641c44098c832d2e127c3b4863f062a00ac2e19071102a1e341e681eb042e0b449ba808d071a092422c811d2012126c31382fc88b306e40f582170ed2127c18a802b04de3bd4a5884dc849302340dc8277049200243b6445385c207ac3b4849f062a18fc2db9073102a1e0c3e08453087617d42cb95d704ee4ddc03b960103961d2a229c02b08fe0b8618081eb80561da419e845308b211f423d85850b56127c383863f062a41cc170821304ee204c641873b05321a341619697037207ac11d81a9054d11ee23e802b093e1da431f831508a641cc383845905c2084c13b881319061cec14c833d0d1a0b0cb4b8639055206e40d48ddb08f511fe116802288fb1164015849f0ed218fc18a845320e61c1c4098c8305320cf417b835108fa54a222cc76908a6214424f85b704c61a32229c769093e1c1c22990810eba0c5422c848306b1116624f87690c7e1c1c14c802b08a64b8c3b68315067a11fc38185bd214e1d64102845909070b0c346447f893e18fc14c92e30eda0c5411182750372015c1ab824708a2508c5f2841888a71da4383829900560cf424f831505ee114c1a8847d2a52320c40990c103fd114e17b802b067a114c3838769093e0c5431f876d0b8a55fc40a872b20c606e423f447d837209dc23e82e108ff09d424d447d9bb6)) (q (ReplayFast.packedGroup 6 0xc5431f858f05ee16a414a8263059209fc13d83010696523c7ee94af0176186a11fc5e90006062c11f82f71c8a16a211fc0030bd242e44098c830d3208b42d4823f0f7a510c166918b000d08fe11f8699045a09dc001818b1ad20fec742423f8bd2000c85c88190eca11dcaa04237a8623de2115c81319061ef42d440f187a21034351838d01e1086e30085e90c7e41cc40a90fb0a5a43c42c88541106e2e820ffc2750b2107f616784ca83f319a4135866a82c7058c0b2827083df3f2c17441bb83c20874323963e836f19ec2e98c0a80671aa43588032828f008c356814683470f9432e83ae83370c6c047419985862014405873b0eca4b6c1ac81a904ee0ad205ac3b30169050e34083950c5102e67398a24812b000c3238199007a066c05c8dd9012a297c4fd91bd14b9025604a82d91405025618685950c6e489c82580f50fbe29ec04a952129f903ee09680fa817306640cd800b0c8e000c5db8089017200fc14f852d0a8229fc67489ff1402050c50340b9817200f43ff90050346201c3e085950c8e06ec2ec41a38ad216e452e89ff061a52ba049c7250ac2156c2b1827b0126543caf584108337066c0cc8647000637643fb8bb7053e14b438687a30b72050c3e685cf0a82210c39285d90e1e1f7462d87870bd24dd41c681a32509067e2e78160833b1c843bd801104f61c947db85630f221b4412a419b8332000c01e87c70f5e1c346ec8647031618342f486b303664d841e188430eaa0b04a8695f2833300ec15681ab09b106561c7841282db132480185292cd5059e0c5862e82c316e43c687c12455054e2dc94df0bbe158429696610819052e016926c8233165425b869b2be104463e0802e821f0474adf41098c9a02da036c10f201601b41ce403b846a00ea03dc21b277100ee1a68431098200ec03d811b2982039408484a90232000c0e5811104ae1e741634111839610c4260807b023604240ff84a88213129c156407ba982130401d81e10cf6509ca7b83ed0af20f6c26780e500f61ab4084407b800601ec05486cb2165042607280030cf6257c2bc86cb021100ee0f0811121c21304a60942729ee441c2bc83d9099e0e6c01d9200828311ac5f64109a35a0eba082c33708c5035617e80438602010a028c0791c7d010e10b80430232101a021c0e101d2085c17d8047023a415c0a08109020a0874001814b0cae035414d83430086014206ac65703ee10a421d8141043a19fc650843f01aa115c1dc82a082970474108821d03dd050610b82fb032504d608e843505d20c1481f410f80de402a053c1bf014e099c20b40ed8602065a063d17907ba00241b58348812312cc126813e80a304dc26f805100f332546a54051826e137c71f40378d5a08b200bc08b0992031c00b8051006e0dcc1ff93a3045a1194332403780a2005c13b803705ee10ec048859300f214b4707875b0d2e0c3c5ce8deb0fc2182c3b9850280f3005c03c8283050a011c0764079802e031c03c80ed0002307203cc051002e09dc01b82f708760244264852d274648dc1e58ab900f103b600b80c7225a19aa028c037002e09dc06382f708760244264808b0cf6376402882d706c203b41b9828f246e44b41e5866b0a5a01e2076c3ff0eea032c9d181bd032901e62c984ed1c1e176c3ad879900f21f72028c0171bb2031c0458283050a014407682cd0cd503b626483ad04be0ffa028c67b0ba6302c8ef9463082a2b1200bc0ed018e00dc17b80910b2606cc04585b1021e084c0e685d1047606dc97981a9207e006c00b905f0a4a0144296813506e6142428387730fc2050433d95d50d2d0506607839e826b132404585890335043e07680c7006e0bdc04881b30992022c2d88107207e043c6a184050b124e64295916d033e117490d410f83520dcc284879904f6003c000810f026a14b4a6881990afe303c91141358b26141c9ab94d4821f4bccb02854a820f1324045810681db132404580ed020f37cc3e7837d0a510006000822c81db022c26481b3021e031c0768dd9020d03b6063808b099206cc076810f83fa0d14124814b078e0ffa083d3470cd503b6116919c818f10ec04585b10c4a191c32480c704ee03b4b1c924123aa0f542989259020e300419e947b0476410c0a940ed818e09dc32486470366132404585b1045a03b48018f29070614a411d9347049219b2076c64b0c8e08b40638277006e196c09284d72321031e01b81250c92191c01b843b012206cc045822d001e08ac063848f0cb619642048d8f0676405c7628d091e4e39bc7c28e9d01da02cc29b8c14818f19242648f29070644b4146866c806f10ec04881b3099216c40588053018e00dc3248f29070644b414681670cd900de21d80910162014c06382770b2606cc045803717fa09943fb810e806f16c409a8431248247542988036826b10ec04885930162014c13b80c7021f08b401186650a4214b400585b7173a1d6c32987dd1f921a82063c59309da123c11684090046072c290800b14ae57e43ad86530f3220548d7876e816306cc04586471bb202c40b08237033a07ec33540b1816213246ec90030c8e022c06383910cf606cc26485b1022214a411f903f03f209940a0844107fe5b743a740b18992376480186470cf610ec0d9808b0b6204d40298529047e4a6481f8265002e1fdc220810f1a86) (q (ReplayFast.packedGroup 6 0x2edc001818b000e0b0c2cb803706a200ac1ba87210b7612d4677402b800600ac003403780060c4c0c580070b2e4bf41ba802b8c1a194a003c04b08ee012c034800301460d2c01586d9012a024405c8313031600dc003953d0ec61d7c3e08fdb141243cc07981690ac615a4258902f0442133c2ee83bb207a09dc07d8e548123012c01580910db1028e025802b01461b6205cc04b00561b640fe834b014700f4048c03704e6001a034c02b00961b6401b800709aa0ab4015804b0db200dc00384d502820d2ca9b8090806f012c01586d9089a01a401e8089069600dc30d94310146134c2f9842707a216a426585e908ee0c24322949d0c0200cc19b801504263dcc136815f037221ca051c04b00561b640348037007a0d2c3239539012318042d48477293900de015804b0db2113400180950316035c01b809101ca36ba048c0370056012c36c8003012a035c226911701ca37c201bc02b00961b64034803d0696000c04a80d7089a50c4a73803701ca015a034c04b00561b6401d85f300d2000c04a82350aca13dc2d44069809600ac36c806908d20d2a034c04b00561b6410e804b0c3600ac36c844d0cf617a432394630c021f2c2c8832b04ea088c08a86330cca10cca0d404b80d20d2c180804b005628bc31b80a300d20d2c005809108fe499ca588307033229da051c04b005602e2034c04b001600ac0348a7705320c240518b11027e03b404187ff21fe431c8c682da81470354121804b005629dc18480a3000612440818113045a051c259942529ee50c42c68581002a3de40b1817502ee07b20a3c04b022608b42608129a8623e92089c0a30006040c06a804b005601a416781e5022603b440390fb29ee2bf410d8b1b023a41840dc81ee8227028c0018103009600ac03482cf0966509457e821b07962c6c1ca85bf02264d9c40341138056012c051800302060b3c10d94f701aa079453b800b22f62c5419981a9203628bc31b873904ee07ba06ac04b005629dc03489cf293e19bc58a8333266209d458d87cb15f901a606a84b301da1ffc802806881db012c015800b24ce28ba034c04b0056001c051800300d2002c025802b14ee0c2406a84b31f761ffc86388050e762bf4884860f018228ba06ac0070056012c05180032abe02e609f800b145e18dc93388050e76030453b40a38146001c09b804b001600ac16c8b1104b203cc53b95070ea20602051c04b00560b64588864b09161304900829f06ce1342034d5cb1621012e025803b0016191c11a821d00d202542349463069629ac53789a3007e12b47254069809601a4234834b0c8e0874a318273000e08d401d82990c8a002c05180b9084e020c85490ff22ee272205ccb09293e271a051c4b7108e527c5844069809609cc156803b09b1012e03485b9007a0d2c02580950532000c18685950016028c05c80f305ba1d543e085d90a5a191c6ec829e8173028ca18804b007a0d2c001830d0016062ca7b84cf054a039409281468147012c001803d069601a4159830d012a002c0c59301017101a601e834b00960254001830d03164c04510404b807a0d2c2ca800b00960684a9b94a7000e2bdc25b913301061ffc87f90c70efa1f6a025d4c10096028c22288090d9e1ffc80290c7100a1cec40387c10f1a04dc01e834b0b7216540058069260e4fe414b89c7108e05441e8926d03aa05aa051c03d069618dc034c99102264f02025c5950016529c025860f0c6e4d94512404b888a201c3e0878d2a6e001c19b85d3294e16e401e834b0b2a012ca6f8d5704ee14b4948808d08260e341ca90c91615015e18f80d71bc500ae076802b0602085c17d86990252004c0df867f00ae0afc08e929300d24bec05380d51f8e028c1f8826f051240fa053c11d060219fc15f92fb042e0bec21080a7068209ba02bc699005604a4076830100ae367c021819682530654094802a832b08fc40c876510261cec0158195060e03b402b82490226002c31b81d70959092611f88110d9a015c124800b0d11092602b860f0c6e27f4512841f144108fe0ca83070056587c934802484570c6c00141ff863200920cad115005503b602b802b0d3202ee11680ec80570d2c02b80bb29e2065451283211442430440a8431098200ac0018ef12b960f2c2c0800703fe086c9728a28843710c433e864904460d1c14f41ff80ae16549728a290c920582015c34b01760c8434c8137005650c41168b00805704dc1a58057017653c40ca8a2514420c8486088190eca1a640058aed1fb254f45c780f3058208cc0154195869615d402b40bb869627f403580578bd2015c17b81ff0696460c88290810eba0c5414c863f0ada320c971860101761f4c2c785a908ee01848b282c906b2084c08e818f0372077c997827500121644046861b0b7a06520ffc30100af17a42d4829508ee02ec18a863f0fa6163c0ff834b09964b8c030908100ae18040c7818d03161d740dc81e504260474001835903de0bec0ef932f075210747ad41ff817606fc2d485e90d32085c17d81ff0c02547408e82f105ce000c009823901024a8411580c7000d07fe05d85e9062a18fc95d8813190645945d881b903fd02ee2f483150d3208b411f80bb08fe07f41a5951d0c02402413d8627001e44b410d8666817717a411f8137217220643b288111fb620543e0878d0b6e) (ReplayFast.packedGroup 6 0x29ea019c637146100ae0ff8a568043002c2ca8021096e1a2c40387c1006600b42dd827b2bae00aa019d61f0016165425b868b0ffe3f24010803321722972019c01500422b2a016c025002100ae0158006804300540108575146d008614b801500420b0c2ba8a848043002c67088050e7618dc15540158016165409b8015000e022c01985b900ba201c40287ff0f1a1f0439d90c729be550c13b827f007212dc884815107a2126430e818d06ae1044016808d00420414153884a80bb4bfc00b4039806616e401e8dd9002a001c02c800b002e18dc6708ce90292201429682770e76191c335816d058206a468d82a880670054003803d0b62022c02c85950066084c01c8ac3146218dc9a9880510161cec3b2807114f500e60198015000e00f40db83cb042600e42d8808b0016165425b80830d161cfc3b280170ffe18dc86387db158201c453c4033807a00540038059006500e600a8007007a0164a9b80338056069200ac015001612ec1ef94311eb604cc7d140158016165425d868b10121b3c27384d5100e0f7ca18803d00b219c409b8033032e00e435685711e8e01a41a780151dd100ce019800b0b2a12ec34588090d9e139c40387c12a860f7c099805c80d3165400584bb0d16201c3e09543034a34744e8405da86219ec09b8461069e3c141178231002a305c66d4059a98208b4b1c810300b21304a1383bb1f49016625d800680af040c248817702ea05940f6404b89763812024c4bd221100ae005802b016211fa015c02b002e12dc5f888070f821654177802b002e022c2d884b717e2201439d87ff200a202c3b2800b0096431c40387c10f1a13241ef859505b20a5c9838bf30092376402e805700b101762ca84b70ad215bc4d281510232288c077814a80b312dc00b8bf10ffe4014a57830705b2000c2ca8bf3218e022c26483df0092016498992371c0e0f2c24a87db0c321de44e84059802e0a3cb3581a91d4d015e114822502d9012e31b901d002253ec03840498ffe431c4038595096e19d4248822d1572345c65f805d00fa1b9437b8fb109ae122c7d6846d089a04dc1de80eb185e24742168496806f1a4c003402b807a02ea004c6f3000e0024001802b000a119c362402b8012137c01580e502de37c2015c4df0006503475780e500f20cf471f40098de61b6c00383cd004600ac24080370206012475787bf284e032c2c68cbd0436450c2df843d097e06e40048c4280931bcc0158481006e040c01194270092047c0d140498206011ca1381a3197a086c34b8277017a0b0c27d402b8de61b6c00383cd004600ac0248cbd0436450c2df9103097e14b42288c4280931bcc36d800700461b1409f84d719163e8c6539143087e09d432491db0c6500ae37986db000e008c01586c51916450c13a82230c925084335402b82061304a1383d907da1304011920107724ee2011c02b003e1bc411680232b96000c18694311601008e00f822d027e14840118133025100de00386c5027e0ac2015c01f0de600dc65e86f1063e04dc3228299000e1a5c0158481000a1b1409f928106da25f43d382a30e8500ae01b802b2cca1d1a015c01f0de632f401b80d70c8a1bc418f802a806f007c37980370006040c003942707b615e426086db0092450c881852d10b24cec7fa844700b10126324813c806f001c00f87d50fde1bc42cb86c5027e0f3c8eb84271fa21ea486387830f821ec41f380370ad2083caeb85d9009209f405a40378b2e0f3c8eb87a90f060f9c1b986f10cee00dc9d5872909de1f5ca229142806f1bc42dd8c430b6a450c2138cbd0c8a1a5c65e8067295e1d4c6418ef922ca1f5c0dc94d280574adc34b4029a3ae1fe438d401f8052001c00f94c100060dd4049877a8053007ca6086470006007c0158089061a13040e59431053e47dc33480290d5a071a014c4c103ba28e200fc02b003e1c843d78029107600dc072800308e2445c1fd818b1b4100de3d7883b00061c7407280571be21ab46fa4029803e001c3d787210b2e50c404880290f42174c19b9625042600540b1827119da09b404e868f206100a618e94b7195631e43568ca2803f00ac003801f0ece588c015801f0ece1e8c4148781000e12d4306830900060cdca18877718f215c4340873d0f520be48e9860f0181007e00383cf0b2e00dc00f870f23ae12d42e987a90c8e025419b870d179a05843e6401f800e00dc1ba8427079e165c32291d7096a2e1c3d487a70f5a431c7e887830f1a1e5487f87650f6202cc1f3802909c60ec424283930e221b9c184801f02161dbca8382c3015e0d6201bc0070b2e54d48eb402ba862012c01580070b2e01a404880a300060ce401b8313033a31e4a5b860d0f41028e01594310c9e19ec26a8fa91e6e197c2178c2506f61a3c5de4091879a0f3c5e94069a05e08842678f36806f1ebc01b870c8097012c26794312a6e000c00382f500560254184818b0c1a0a94a2181250ca60b3417c8f18809754dc57540378f8e0c8c387402b80561f1c04a84d522ce54dc00385970cee00dc35582cb0e1a1c3c1e68209296e0fcc27687cd240e00fa01bc677012a54dc003859727ae0b2c386870f0f9a0f3410483f280570b0c0038597005654dc26a9431006e0b0c3ad84710f32328c2a74037aa6e193c843875b01fa1e642c0820904f62f8416f86288057)))) (q (q (ReplayFast.packedGroup 6 0x62c116802d01e618bc65e402d8006438406480f509ba38aa010c01f045a000422f833d005a008400384c109763e02010c02d003e1484010847e805b007c000833d08be08b400180c9006e132416240218236438200fc03d017600f40008003045a062c21d8301000e11fc0e580c9170e1054379401586621f1a000c015000200843b78701005a00f400f80490ef613242b083cb019a15ac297965f036e1be2016c01500421b6c02c80310df200b4b0f877a805b008400a86db00b200c437c80010e021dbc14b804f0eee00b4b1c81b317a615ac31c87c8805b005400080210e021b6c18790a71022425402c80310df2013c3bb822d000e50c411b91d7038a015c5e9402180420054019806308761bc4019800100d200d4016406980c600cc00080152c3e13340d990ed0a3e213c40a85932be5018e0198015000e0f34018802d00c6587c0114063804250c40e28033000e0f34018802d000200540318307009e135c260810d099a4b943b34063800e0f3401885972862008411682371742015c2968c4109ad00ce010822d0002005409b867700661a5c00b8629061e001ca1884ef0c7643b40e282370b2e0f3423c881500ae05142b840338cee0b3c010822d0b72005409b829705f200cc003943100460b4c655830f1cae07141d1823701e605942b8817702ea12d40f6403380420be41678001002a58e426481b30b6200cc031804f10a6310c3cd857b02220e8a031c22d09ae200c0318f9b0a760e5428a406385f20a5c33b85b900e201a4031882f1f620c3c72b856d09262e22034c59300d21c6a038c593109a0f44034c52f06de0322010c015007a007ca6080490ac20f2c1e886530e4208540db87a0800300841e5801507de0244003856100021dbc02c86db007a1dec0db82150df1016600a876f07960fbc048800700d210ec3bd400180420f2c1f783d1000201c40644001802a00841e583ef07a2194c04880070992158401e864d0e4208543d0805900ea0004a314071802a0f2c1f786530122001c034843b0e4101a62b3856f052e0be41878e9905b5018e8a186f30a8a1f5a027d537045a1052000c5d10002192480180b7039e11ca010c049045a013c0108031026e4f540e6825100c60f7cb1c84c909ae3a347d4912717261222031c0490042013c018961f286200541168023103a071411b805709ad013e0108049009d01760568006809f08b48c581cd0599008600a8049081e00c409b8c430df21e64027802d0fce0be414b885300421e04ae587a121820de440a881110321e343e08fdb0eca0b6c2b194df0592116a010c02d0fce04dc010404980920cdc2e98059002a00f400f84c9298220a402e80792216207c10980b1002e16c404581b305ee20c403180710e021ddc2b58bd30c8618e4034407185860c24418821300e214ec28a85870f1643f41ca87632bfa3dba038c63900fa1bd401787e10fd21cec3b2807080fb18e432285450e3601a62138ef90c3e1d8439f807080c71f343d1870d0a8a00fa02ec5d3002a00f400f84c900b20224801867b0212073c2fe40498c8e00c402c94c1007a20a400a801f0df21e643d0802d0f021c3c21381b30af613b42c986390a8a018c0cf879a806300c4024805989aa459c00a803d003e132426a867b000254cc6078c252006486cb2083b707424f5c2e7815d07ea28e2024c031045a09ec052800e806b005418c803500b21c0402490c080b30c6400a90a71026320c02c876f17621c3202cc319214e012602c8814806b1f1c3ad8fed099900ce121885304f616ec1048033218a204401a8fdb27f21dba019c6db2286008c06481b30806164c3eb403180d200cc13d801500fa017402480310d2e1dbc340908d0c51012665e870d06320122018c31100921c0436d8031214d0126121827b0876012400387e10b2e4194143846e80bb090c2d0877b00ba1f1a03ec86304860b3c2d082f919722f3c65e40698066005401e80890c8e01a203cc77b0ece133432085190382339a034c27b0b76090c2d0851b00ba1f343e387a3072a14cc9fc405d99720adc3b340338066005402e803d003e02242e784c92006042412193310992005c08382c3225a0b5c14781f304a20f5a02ec033062209ec12180150c9208b400785ff225a0a3c333852d00ba0b0c79d405d8d2e1a0400b863d106e37aa02cc7c1009100ce00a87a30e1a1acc0198cbd2372205440887c11fb626ec9fc800708761f1a019c015007a007c04485cf0f8e132401981b92006042201ac30b0412205440887c11fb626eca578038806709ec104830b03d21c9c39686d11fb644143f494af02a61dba010c29705f216e431e91b91cae0c94187881510222064a47878d0f823f6c3b280db006900562ca8021002a2e6402e8007001600ccb42880700421ffc7e48015002e01643e0804900d6342a02ec0210066093c00a40498876587c00389bb004900560198021002a016409b80c900165a143ff90c7100a1cec40387c10b2a19c4a6f9365096e054430e804906ae001c155801680670084019800b0b2a183c9b24039802e001a019c6370042005402c8137019200cc50a8015017500ce31a86371482184430585b9001616545d9830f0d3a5614839856f0efe1f7400b85ab102a001c3c683e90e221042010c059002a0084064800b00665a143ff8fc92172) (q (ReplayFast.packedGroup 6 0x4e00f8012800b007c00240e7803e0962072c01f03a1037e00f846e8193007c06440dd803e108a06dc01f01cd036600f852080cf007c03340d7803e216a06ac01f10a5034e00f8456819b007c09f40cb803e363a063c01f104902fe00f84de817b007c3eb40bb803e26ba05cc01f15a902de00f89e2816b007c51f40b3803e2a12058c01f13b502be00f8aca815b007c19d40a7803e0cfa052c01f09ad028e00f84da8143007c26e4097803e2a4204ac01f14d1024e00f8cbc8113007c621407d803e1bca03cc01f0de101d600f914280e7007c36d4071803e1b12034c01f0d2d018e00f8a3680bb007c5734057803e2d1a027c01f166100c600f8a4e803b00c4324801c80630004007848f087e015c006803104d2013c14582f3003e00040f28253180e02746d391f080b3049c007403180623ea202bc4c1001d012e33693a3232100c688b804a801f003c001800104d2015c7d48e8d078a31ec01880e51c4d00c60188057801e445c7d4403189163a32007c00f000200c474681910732094c794866d024a0e0c17580548063003caaa8001034e04840068fa9022e113c027400f9f5200040078155091e0efcacf844a801f007c98b8825000e04dc9d7841d0322032c05f8e8d091600347d8813f096a12ec018805117a6581c662800f1a32362c2e18815048a0f82028c01f000e04fc187802e809f007c06c404b98a6000a024c01f0679011600f833d0cfa00040f28419048e4b9c09a404383ca043a01ec63f018205f439b85691f9241c201dc0012c3e130408183ef0436505c0bb81e5023a56fc80d8435025e4bea01cc1b3086d00de00f80dc806b030c214402b805608aa017c4bb096a1c8200fc001007600bc00f40338b3a166400381b3007d00be01781aa806312ec25a871c805f000415684d5003d00b605090768047488c1fe80a107fd008604581b0803f0004323821d03c2007c01083290606032c0508023037a19b2011c0010652037c33340218002007c0d382ad007613640dd8647043a07840aa802100e6008cb5b844707a60ffa011c4c9003d0086000815b06c5007e33d80010076087432382ad003e055412e91f704c200849d785fb040e025a010c001043a055a00fc0010cce45f4a0784f9037a096a00ec001044609d419781f50ccd005e6888006801b003400082ad2a7606ac12e400d860200040df800d2c3e040488a90090c62005c00f802104ba05d42458ca5003a074c96f8449051100763188627042e0c0433f8081003a34cc1b58289085207e4113960528e10086000800d2c3e402400b801f00420b3489681fb088500863189115042e0c040df8021088608f49e980232a3208cc0d74023891621c2010d61f042e0c0417d81bf0cfe08440fb80e9182e54642468870803f0c0488a821705f605940ed8253225a0d4c2479518802f0034b0f9009222a0c0400b816503b644b402240178002003488a8101037e587c804862706ba4b7c9e9811504ea18c410b867f002e05ec12e848b1c661994652868f2c0a46942058442802f085c18082fb01c6122c1cc400d842e000418082fb0006003426e80171b9647840c980e100a1005e00080030876085c18082fb037e367c08e82e705e2110c0da917901022dec06380e4801b00047f090090086029a000c021001a002c0008003002e007a010c007001a002c0008003003e0c6c25d8b66802f005c18d8e12802f18dc00b400d8002007c34c800d067a007c34c822d0002000c18d818b02b1003600680010006007c180824d09663142006c0010006007c0e48813190620543e0878d063616dc018844d00421ebc32987e50fc62f4c31f9697256e271406987210876001c36a8c9f2bce592c623827d0019008600f800100060c6c0178031003e1a640008003039220643b288111fb6204c641881506360cf401193610ef61f1cb4b82c3037200b4003818b004100b63e0878d0daa579c3738fb30021008e011875b01ea192c00b848b005a001a018c0010006007c0e488111fb6204c6418031006600d401b86b317961d6a01bc7bd26c21f1a01ac68126c21d9a019c001003e000c0e48813190600c421d8007063602b2018c00306361ebc41d82d50ca500be21d805c80430d6c1f5835f05ee1d34010402d879e16dca5c8811212a127430a88150f821e3418d810b2bce03c41aa814c80471d6c7eb86528043149c3cc401f8002000c0108095062600b414c801f0b2a002c011863725fe14d482582c32602489c40688050e82061c0c481390ad21cec15c90a1035a33a2011c001002e001c0058595012a000c25d868b100e1ffc40586471bb21f04802876521e654f42b482c126e5007e010802d003e008c00080950006005c1618033005e062c1e1402f800202540018299002e0b0ca4e82f9062600c43d0953d0c9e174c3b181b3036e1f045e985870796164c0b0802f0e3500ce00080950006438407981668063000400184710ca60b840c58c830ec20f8a016c021003e00b4011802d0ef60004001802d031602543ad82c30626024c00885d3189e1c841e881b308ea193c018876306b60bdc05840318a3e164caf98161109d00b60008095005a001c018800b00060c4c31b92ff203a0b0c402880b00221cec3b282132a4900c601c802d80160dd42dd827b0095008600f80210d2e1bc401180010006) (ReplayFast.packedGroup 6 0x24abd802f159900c60058001001e0a440158005002a00246b88031006701644084031aaf643048d38b268057002400fc19b011e00ac001961f003d00bea398a86804b001406e401f801615d40478e492131001601780010012001425d801f039649ec3ff8fc904360dc479085c31b59007e00284bb0012130401b810d0396587c183927b2c9e0092002c001000a007c3b380e5006d007e0008681052e002418781cb0862130402087a3179e56142b6806105861e043ae8c83031645541ac8003037209dc778803b0b1a106a002c03100660024001831b2af6205c38588111fb603f433e800f08620014073801f01e60a4c16e81810f8d00ce01880010436012c07e8033015a00041f78fb90b1a15e4260800f044219f407180352ce60bec7a281831d6e094c3e685171e9900d600085810af2003c0718125181a305c03681a300bd00ce00083ef0b1a15e401d82e9023a01a4157901b17f5007e32a86328013000400f864b0916002426095cb053e038411186128013007c00480a115d50026000800f003e00544f8848b0012047422884f9268e05b2004c00f003e00544f882c10012032425b848b0c96002c00680ad019600d41e88083053a1d2487f87650f1200cc1ad835926ca1a2c0c786150c3a1ffc8638499007a025457f80ba807b00040798185089a0af415d80d118ee077c83c81790df60e340468735250e0a0201ac009016202bc3fa8062803f00c4004801f015e00d439b873b200a2014019935300c500d600f80b3006202bc0048035009e18d40f58062806b00040048333035200f4031401f80620024005801f0ea643fc39d880b22f600fc01a80830b3a00bc064403f8002002404b80b900ae0ccc0d480b5007b0b0c8c4401f800206fc0188009001600cc01a8097017243cc8bb8205016e047400f8007097649ec40388050f061ceca2e8fff06e601dc144823b00ae06a431a92db0169007e000800900160a4400f808b0f9e019c06480b50352020c39f92da80670004004800b0ac616742cc803321e6001c148805c806b00240058b7f0192130400f800709761a0a018c4a5001900be00f8006801f003c20a80e8801f000420a84c1086219f4007801f017e0fbc2bc858d0b020f64017803102aa056c119838b2402011c60392f306a6021c11d4031800219b42478316805f105400780bf07de16042bc801f0982000434784f9005e0c5a00ac001002a032411980350062002406484b70016019c34488050e76030401f40358002002425b865d0422082c100852d0dfe2fdc1b981a904a600040438335047604cc294843308950056000852d03ce08441198223040200d432f820b001a0e1400a8629099a0be43288fd70f36000c109803d207e10d40978238807b00040f78f3705861f3200ac001044614b40f38211046600d400683850cbe082c06390ed102a43ec3c781b9007a1d6c02a82e900ca000c0f7801505863cda032c00105d204dc0244055801a0e1400892750f8d00f6000852d21da205487d878f10223f6c3e188130c7608cc187805500ca4a9c9fc82f9052e03e407b857b291e2e2431c8505085600f40f140658f3249d4359405580020c3c29690ed102a43ec3c781b90fe6205c385822302aa197410881e70086023402a80650006062c0a7406580020ba402181ef02e21dbc8c3814280ab000429690ed102a43ec3c781b9008618ec2de813b000602741294035801a35c400680350b0e1c6c32987210b7a18ecb4490a7259a18e417c8297179e3f74ab2856d1022523c1b280cf0ee61cec7ed850505b6019406081e2806b015401a90a7018a158c4088a4122e62b5a02aca43099a18dc5cf8a94806b18ec2de800b246203149634009801201c403a805500d2004c01a80888027000400680130186421a038c0010012090402a81b303e2114427c89f080ab00242ff807d00120154034c001023a07940d981730aa20c147da841c80ab01a403a8093011240ec039403580d2024c161807901b2457a004c001037e024c0348009001a00d400980c305ce01cc0e190b1011201d481d807c801300040498069058601e4004807100fe192c217848b015202240f2811d013201540b68437268e40fc172804903de313202ac001023a0794245864b037e001c06683cf21ea000c02a839b0c5a006c6128bc503dd0266000848b085e06fc2258133013101560008223065a07344f8940f00a901fe000800900e201e433b80d9017a01a431c8093052a13b403e86450e46109c003894324aa1324045802303521f14195843501bd002600080eb00fe02a404482e3001102a603c809300d20b0c05e863928d101fe0008221086219f40df864b181e572c4f891b5000601240228211041632b409280e1015201fa075c0eb082a007c07440eb8002036403c809300d20b0c0df800701d6122c247807d06a609e403980752076440c044852d05e503ae00081bf0126100403a915f01120794179841702aa3ed422740e9814a003a033c6350c6e00c2020c63f008100a60488bd30b8600a4206838d06550166366829d22f603249dd800721ca2b5c18785111481012e40e806700f100be32f86630406055400796b704a202fa013c007019a211c01786510289007600080ad18fa01b40bf400f801e132402c801d1f5213e4025401f803e009a004c01f0011))) (q (ReplayFast.packedGroup 5 0x572c002400d801a002c0008019002e0034004800f06360074105823304460f0426690bb24b2001a00ec00f003208844f88004803300340048005001e005418d818b041a1d941fb835a802f00340048005001e0c9c0058fd9041a2e8c07990ff0ffe4b549dd8811000e4d34008c01500b100360048011001a005c5d1875d063604dc40f832500320084004818b0039008640f8325008a1e6200ec13700c20114387401988e245ba00bc0fd05f2194a008c00d00121c840c5875b01fa39143e3400d801e124400a800513e204dca078193009200240508e94800b003400b80490012005c001800501463a540008005002e028c004800306360064008801d1efe12d401c8006803b0004008812d02560bc200cc001000a0094004801700060c6c38e957b102a1e344089095003200a40034019801a005c0088049000200e2008c005002e028c001800d004a0024053801100321e840268bd28023000c008804d0ef5006600080050012003400b80030636003c00c80070992028c14880a71fae03d417b8e2119be014c045929901ae4cd200cc025001a002400b8003063600140158fbd00120014012800d002e000c18d802b0f4219443294017803204cc00b40198002005c2648021003a1204247828b0031007600e80168043003c0028017014a049c71e8661003b04c40008005014a005c093800f002a036c00e8ca7037e0fe40fb80e3070d0076000800f002e036c00280a5024e003401282f101aa007200bc01700460084069800102460bc2010c001004600840978434804300040078005002a008c006845105ee029400b8009004a009c046809f0042001c1b4802d057e014465d40218002027c08e8020805b024401583a30f1a0b443bb89eb17a5009e00081bf008640fc2ac901a8047003401280d5002e00140528023024a02b477040238002005c06981850046014c045802d06a5008e0028009004a003406a8839218a205c367802709cd005e0008017001e123c2408005002a00bc2288001091e0d4c0108eaf275e010c21a903f0bfe406a010c0010116008c1b1802106ed00be0008353037e00340028025001e005405280190116008c1e4832b201602b40ec80ab108900660028009004a003406a8839218a205c3678034802f0004007848f090200340028009004a005400c80ff005e0d4c10c8081087202941cf832b105e217c40b86cf006200dc04d806f088e0e9c9f78016806f00340028085006b009c27140318002027c02d8042805f000418380d50516087c04f83a480571c844f58766801b00140064025800a003401580250062001c25d800b24f61ffc7e4802b000a) (q (ReplayFast.packedGroup 3 0x2640b68451281601ea005c001001e005c00a800513e2503c347848b085e192c83c861320820e84144801b06f64eb409981bd0aed001e000800f002e005400180050c960024390875b001a1a1400591050f8e18fc3e888130916320c8b292b7037203441769079099a0e342de810b04964dd4003400d8006012a005c0010012000c00b875b001e0054002864b0f8e18fc16187d10756204c24582771906459495b81b901a20bb483c90410131000e0068003000a572c00780150022002c004830f0aea0064518803321810066004806b002300240058017003e2b0c2e18011102242dc52f40118022003a00bc00d0006) (ReplayFast.packedGroup 2 0xa004c0048007061e00040078017002a000c002800913e2002c31f863b00221f32005c001001e005c00a800513e200340058011a84209d2006c001001e002400b80030d3e204c6418015000a27c4a07868f0582122c2178007103e034415e9347225a1acc19986510e1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35519 : (runProg 6 (evenMask 217) (s35519,get4 s35519 0) p35519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h40 h47 h48 h64 h74 h78 h86 h91 h96 h103 h106 h112 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s35519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1015 68),(R (R Z5318 u90 90) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,Z6362,Z1973,Z1973⟩,⟨Z2907,Z7295,Z2907,Z2907⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4312 u90 90),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R Z1205 u22 22),(R (R Z5460 u91 91) u103 103),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2242,(R Z6598 u64 64),Z2242,Z2242⟩,⟨Z3158,(R (R Z7476 u40 40) u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z628 78),Z4720,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5674,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2576,Z6837,Z2576,Z2576⟩,⟨Z3443,Z7671,Z3443,Z3443⟩⟩,⟨⟨Z756,Z5045,Z756,Z756⟩,⟨(R u106 Z1746 106),Z5978,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2744 117),(R (R Z7024 u40 40) u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3672,(R Z7793 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4057 u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5352 u90 90) u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6442,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2935 121),(R Z7367 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z328,Z4404,Z328,Z328⟩,⟨Z1299,(R Z5497 u91 91),Z1299,Z1299⟩,⟨Z2323,(R Z6658 u40 40),Z2323,Z2323⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7553 u40 40),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4938 u90 90),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1566,Z5707,Z1566,Z1566⟩,⟨Z2659,Z6907,Z2659,Z2659⟩,⟨Z3505,(R Z7699 u40 40),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R Z5208 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u103 103),Z6050,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2781 117),Z7191,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3732,(R (R Z7836 u40 40) u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4108,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1128 86),(R Z5391 u90 90),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6494,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u57 Z3013 57),Z7425,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4512,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,(R Z5533 u103 103),Z1394,Z1394⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6698 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u124 Z3301 124),Z7601,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z711,(R Z4961 u91 91),Z711,Z711⟩,⟨(R (R Z1604 u91 91) u96 96),Z5802,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u124 Z2694 124),Z6936,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3574,(R Z7730 u47 47),Z3574,Z3574⟩⟩,⟨⟨Z938,Z5234,Z938,Z938⟩,⟨(R u68 Z1859 68),Z6190,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),(R Z7224 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4240,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1164,(R Z5425 u91 91),Z1164,Z1164⟩,⟨Z2222,(R Z6545 u40 40),Z2222,Z2222⟩,⟨(R u124 Z3097 124),(R Z7447 u40 40),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),Z4628,(R (R (R Z540 u73 73) u76 76) u91 91),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨Z1472,Z5572,Z1472,Z1472⟩,⟨(R u48 Z2467 48),Z6785,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3372,Z7641,Z3372,Z3372⟩⟩,⟨⟨Z739,Z4998,Z739,Z739⟩,⟨Z1659,Z5837,Z1659,Z1659⟩,⟨(R u53 Z2724 53),(R Z6989 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3616,(R Z7760 u47 47),Z3616,Z3616⟩⟩,⟨⟨(R u4 Z978 4),Z5283,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1933,Z6310,Z1933,Z1933⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7256 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),(R (R Z5323 u90 90) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1990,Z6394,Z1990,Z1990⟩,⟨Z2911,(R Z7304 u47 47),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z269 78),(R Z4340 u91 91),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1215,(R Z5475 u91 91),Z1215,Z1215⟩,⟨(R u106 Z2270 106),Z6610,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3181 u64 64),(R Z7483 u47 47),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4921 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1554 32),Z5681,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2585,(R Z6855 u64 64),Z2585,Z2585⟩,⟨Z3464,(R Z7676 u40 40),Z3464,Z3464⟩⟩,⟨⟨(R u32 Z766 32),Z5052,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u106 Z1755 106),Z5994,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2749 117),(R Z7033 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3682,(R (R Z7807 u40 40) u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4064 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1107 86),(R Z5358 u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u57 Z2099 57),Z6453,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2939 121),(R (R Z7387 u40 40) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z333 u103 103),Z4416,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1310,(R Z5502 u91 91),Z1310,Z1310⟩,⟨Z2342,(R Z6666 u40 40),Z2342,Z2342⟩,⟨Z3245,(R Z7575 u47 47),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z692 78),(R Z4944 u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1570,(R Z5728 u103 103),Z1570,Z1570⟩,⟨Z2663,(R Z6911 u40 40),Z2663,Z2663⟩,⟨Z3539,Z7705,Z3539,Z3539⟩⟩,⟨⟨Z864,(R Z5216 u91 91),Z864,Z864⟩,⟨Z1818,Z6062,Z1818,Z1818⟩,⟨(R u117 Z2785 117),Z7195,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3738,(R (R (R Z7841 u40 40) u47 47) u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4120,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,(R Z5396 u90 90),Z1135,Z1135⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6514,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7431 u47 47),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4536 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1406 32),(R Z5540 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R Z6708 u47 47) u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3323,(R (R Z7620 u40 40) u47 47),Z3323,Z3323⟩⟩,⟨⟨Z719,Z4967,Z719,Z719⟩,⟨(R u32 Z1609 32),Z5809,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u124 Z2700 124),Z6942,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3579,Z7737,Z3579,Z3579⟩⟩,⟨⟨Z943,Z5252,Z943,Z943⟩,⟨(R u68 Z1864 68),Z6206,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2833 117),Z7230,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4256 u90 90) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1175,(R Z5430 u91 91),Z1175,Z1175⟩,⟨Z2228,(R Z6557 u47 47),Z2228,Z2228⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7455 u40 40),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4643,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,Z5577,Z1476,Z1476⟩,⟨(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R Z6800 u40 40),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u40 40) u47 47) 48) u64 64)⟩,⟨Z3380,(R Z7646 u40 40),Z3380,Z3380⟩⟩,⟨⟨Z744,(R Z5004 u103 103),Z744,Z744⟩,⟨(R u65 Z1692 65),Z5858,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),(R Z6995 u40 40),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3632,(R (R Z7767 u47 47) u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u4 Z986 4),Z5290,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1947 u40 40),Z6322,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2893,(R Z7264 u64 64),Z2893,Z2893⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1044 u22 22),(R (R Z5329 u90 90) u103 103),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6409,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u57 Z2918 57),Z7335,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z296,(R Z4368 u91 91),Z296,Z296⟩,⟨(R Z1233 u96 96),(R Z5480 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2295,(R Z6630 u40 40),Z2295,Z2295⟩,⟨(R Z3205 u122 122),Z7510,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z4926 u103 103),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u32 Z1558 32),Z5686,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2610 u122 122),(R (R Z6871 u40 40) u47 47),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3489,(R Z7684 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z786 78),(R Z5196 u90 90),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1773,Z6010,Z1773,Z1773⟩,⟨Z2753,Z7179,Z2753,Z2753⟩,⟨Z3688,(R (R Z7822 u40 40) u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4076,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1117 86),(R (R Z5365 u90 90) u103 103),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6466,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2944 121),Z7409,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4479,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1346,(R Z5521 u103 103),Z1346,Z1346⟩,⟨Z2347,(R (R Z6672 u40 40) u64 64),Z2347,Z2347⟩,⟨Z3257,(R Z7582 u40 40),Z3257,Z3257⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),(R Z4950 u90 90),(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨Z1593,(R Z5742 u103 103),Z1593,Z1593⟩,⟨Z2670,Z6917,Z2670,Z2670⟩,⟨Z3547,(R Z7715 u47 47),Z3547,Z3547⟩⟩,⟨⟨(R u86 Z891 86),Z5223,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1833 4),Z6082,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7200,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3758,(R (R Z7850 u47 47) u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4208,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R Z5410 u90 90),Z1146,Z1146⟩,⟨Z2193,(R Z6530 u64 64),Z2193,Z2193⟩,⟨(R u121 Z3039 121),Z7435,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z493,Z4592,Z493,Z493⟩,⟨Z1449,Z5555,Z1449,Z1449⟩,⟨Z2440,(R Z6730 u64 64),Z2440,Z2440⟩,⟨Z3339,(R Z7627 u47 47),Z3339,Z3339⟩⟩,⟨⟨(R Z730 u47 47),Z4973,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u32 Z1617 32),Z5824,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u124 Z2706 124),(R Z6958 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3591,(R Z7742 u40 40),Z3591,Z3591⟩⟩,⟨⟨(R Z964 u91 91),(R Z5259 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1885 53),Z6253,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2845 117),Z7238,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4280 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1179,(R Z5448 u91 91),Z1179,Z1179⟩,⟨Z2234,(R Z6565 u64 64),Z2234,Z2234⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7461,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4688,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,Z5583,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6821,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3386,(R Z7654 u40 40),Z3386,Z3386⟩⟩,⟨⟨Z748,Z5025,Z748,Z748⟩,⟨Z1706,Z5868,Z1706,Z1706⟩,⟨(R u53 Z2736 53),Z7005,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3639,(R Z7781 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R u68 Z999 68),Z5302,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,(R Z6338 u47 47),Z1957,Z1957⟩,⟨Z2897,(R (R Z7280 u40 40) u47 47),Z2897,Z2897⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5335 u90 90),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2072,Z6416,Z2072,Z2072⟩,⟨(R u57 Z2926 57),Z7353,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z307,(R Z4380 u103 103),Z307,Z307⟩,⟨(R u57 Z1248 57),(R Z5486 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2319 u47 47),Z6646,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3211,(R Z7525 u40 40),Z3211,Z3211⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z4933,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u32 Z1562 32),Z5700,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2634,(R (R Z6882 u47 47) u64 64),Z2634,Z2634⟩,⟨Z3498,(R Z7691 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),(R Z5203 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,(R Z6028 u64 64),Z1794,Z1794⟩,⟨(R u53 Z2758 53),(R Z7187 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3725,(R Z7829 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4100,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1124 86),(R Z5382 u90 90),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u121 Z2126 121),(R Z6489 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),Z7421,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4500,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1362,Z5527,Z1362,Z1362⟩,⟨Z2356,(R Z6688 u64 64),Z2356,Z2356⟩,⟨Z3263,(R Z7591 u40 40),Z3263,Z3263⟩⟩,⟨⟨Z706,(R (R Z4955 u91 91) u103 103),Z706,Z706⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5749 u103 103),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2689,(R Z6926 u40 40),Z2689,Z2689⟩,⟨Z3564,(R Z7721 u40 40),Z3564,Z3564⟩⟩,⟨⟨Z917,Z5229,Z917,Z917⟩,⟨(R u68 Z1851 68),(R Z6098 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2809 53),Z7217,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4220,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,(R Z5417 u90 90),Z1158,Z1158⟩,⟨(R Z2210 u47 47),Z6537,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3086 124),Z7442,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z514,Z4607,Z514,Z514⟩,⟨Z1464,Z5561,Z1464,Z1464⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z6758 u40 40),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3353,Z7635,Z3353,Z3353⟩⟩,⟨⟨Z735,Z4978,Z735,Z735⟩,⟨(R (R u32 Z1628 32) u64 64),Z5830,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2715,(R Z6979 u47 47),Z2715,Z2715⟩,⟨Z3596,(R Z7755 u40 40),Z3596,Z3596⟩⟩,⟨⟨(R Z969 u91 91),(R Z5266 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1914 117),Z6298,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7244,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),(R Z4292 u90 90),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u32 Z1187 32),(R (R Z5455 u91 91) u103 103),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2238,(R Z6577 u40 40),Z2238,Z2238⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7472,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z619,Z4708,Z619,Z619⟩,⟨(R u32 Z1501 32),(R Z5659 u103 103),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6831,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3427,Z7660,Z3427,Z3427⟩⟩,⟨⟨Z752,Z5034,Z752,Z752⟩,⟨(R Z1736 u42 42),Z5962,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2740 117),(R Z7016 u40 40),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3647,(R (R Z7786 u40 40) u64 64),Z3647,Z3647⟩⟩,⟨⟨(R u68 Z1008 68),Z5312,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,Z6350,Z1965,Z1965⟩,⟨Z2903,(R Z7287 u47 47),Z2903,Z2903⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),(R (R Z5319 u90 90) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,Z6370,Z1974,Z1974⟩,⟨Z2908,Z7298,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z263 78),(R Z4316 u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u86 Z1209 86),(R (R Z5462 u91 91) u103 103),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u48 Z2247 48),(R Z6600 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3175,(R Z7477 u40 40),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z629 78),Z4729,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u78 Z1536 78),Z5676,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2581,(R Z6842 u40 40),Z2581,Z2581⟩,⟨Z3445,(R Z7672 u64 64),Z3445,Z3445⟩⟩,⟨⟨Z757,Z5046,Z757,Z757⟩,⟨(R u106 Z1749 106),Z5982,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2745 117),(R (R Z7026 u40 40) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3675,(R (R Z7795 u47 47) u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4059 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5354 u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2082 u112 112),(R Z6446 u64 64),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2936 121),(R Z7369 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z329 u103 103),Z4405,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1301,(R Z5498 u91 91),Z1301,Z1301⟩,⟨Z2325,(R (R Z6661 u40 40) u47 47),Z2325,Z2325⟩,⟨(R Z3237 u47 47),(R Z7555 u40 40),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z4940 u90 90),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1567,(R Z5721 u103 103),Z1567,Z1567⟩,⟨Z2660,Z6908,Z2660,Z2660⟩,⟨Z3521,Z7701,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),(R Z5210 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,Z6054,Z1815,Z1815⟩,⟨(R u117 Z2782 117),Z7192,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3733,(R (R Z7837 u40 40) u47 47),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4113,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1129,(R Z5392 u90 90),Z1129,Z1129⟩,⟨(R u106 Z2173 106),Z6498,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3014 57),Z7426,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4520 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1395 32),(R Z5534 u103 103),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u78 Z2383 78),(R Z6700 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7602 u47 47),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z713,(R Z4962 u91 91),Z713,Z713⟩,⟨(R Z1605 u91 91),Z5803,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u124 Z2697 124),Z6937,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3575,(R (R Z7731 u47 47) u64 64),Z3575,Z3575⟩⟩,⟨⟨Z940,(R Z5247 u103 103),Z940,Z940⟩,⟨(R u68 Z1860 68),Z6193,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),(R Z7226 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4245,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1165,(R Z5426 u91 91),Z1165,Z1165⟩,⟨Z2223,(R Z6546 u40 40),Z2223,Z2223⟩,⟨(R u124 Z3098 124),Z7449,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),Z4632,(R (R (R Z543 u73 73) u76 76) u91 91),(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨Z1473,Z5573,Z1473,Z1473⟩,⟨(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),Z6786,(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u47 47) 48) u64 64)⟩,⟨Z3373,(R Z7642 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z740,Z5000,Z740,Z740⟩,⟨(R u1 Z1663 1),Z5853,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),Z6990,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3617,(R Z7762 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u4 Z980 4),Z5284,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,Z6314,Z1942,Z1942⟩,⟨Z2890,(R Z7259 u40 40),Z2890,Z2890⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1039 53),(R (R Z5325 u90 90) u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1996,(R Z6398 u64 64),Z1996,Z1996⟩,⟨(R u57 Z2914 57),Z7305,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4352 u91 91),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1218,(R Z5476 u91 91),Z1218,Z1218⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6614,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R Z3182 u64 64),(R Z7485 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z639,(R Z4922 u91 91),Z639,Z639⟩,⟨(R u32 Z1555 32),Z5682,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2602,(R Z6857 u40 40),Z2602,Z2602⟩,⟨Z3465,(R (R Z7677 u40 40) u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z768 32) 48),Z5053,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R Z1761 u66 66),Z5998,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u117 Z2750 117),(R (R Z7035 u47 47) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3683,(R Z7818 u40 40),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4065,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1113 86),(R Z5359 u90 90),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u57 Z2100 57),Z6454,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2940 121),(R (R Z7396 u47 47) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z334,Z4420,Z334,Z334⟩,⟨(R Z1311 u10 10),(R Z5504 u91 91),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2344,(R (R Z6669 u40 40) u64 64),Z2344,Z2344⟩,⟨Z3246,Z7576,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z693 78),(R Z4946 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1571,(R Z5730 u103 103),Z1571,Z1571⟩,⟨Z2665,Z6913,Z2665,Z2665⟩,⟨Z3540,(R Z7706 u40 40),Z3540,Z3540⟩⟩,⟨⟨(R Z885 u22 22),(R Z5218 u91 91),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1822 4),Z6070,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7196 u40 40),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3739,(R (R Z7842 u40 40) u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4189 u90 90),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,(R Z5404 u90 90),Z1137,Z1137⟩,⟨(R (R u106 Z2183 106) u122 122),Z6518,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7432,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4540 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1418 u60 60),(R Z5541 u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6710 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3325,(R Z7621 u40 40),Z3325,Z3325⟩⟩,⟨⟨Z722,(R Z4968 u103 103),Z722,Z722⟩,⟨(R u32 Z1611 32),Z5812,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u124 Z2701 124),(R Z6943 u47 47),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3585,(R Z7738 u47 47),Z3585,Z3585⟩⟩,⟨⟨Z944,Z5254,Z944,Z944⟩,⟨Z1871,Z6214,Z1871,Z1871⟩,⟨(R u117 Z2834 117),(R Z7232 u40 40),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4260 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1176,(R (R Z5443 u91 91) u103 103),Z1176,Z1176⟩,⟨Z2230,Z6561,Z2230,Z2230⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7457,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4644,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,Z5579,Z1485,Z1485⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),(R Z6812 u40 40),(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3382,Z7648,Z3382,Z3382⟩⟩,⟨⟨Z745,(R Z5008 u103 103),Z745,Z745⟩,⟨(R u65 Z1698 65),Z5859,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2731 53),(R Z6998 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3633,(R Z7768 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u4 Z987 4),Z5291,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1948 u40 40),(R Z6326 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2894,(R Z7266 u40 40),Z2894,Z2894⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5331 u90 90),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6410,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u57 Z2920 57),(R Z7340 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z301,Z4373,Z301,Z301⟩,⟨Z1235,(R Z5482 u91 91),Z1235,Z1235⟩,⟨Z2302,Z6634,Z2302,Z2302⟩,⟨(R Z3206 u122 122),(R Z7511 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u78 Z680 78),Z4928,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1559 32),Z5696,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2611 u122 122),(R Z6872 u40 40),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3491,(R (R Z7686 u47 47) u64 64),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z5197 u90 90) u103 103),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1777,Z6014,Z1777,Z1777⟩,⟨(R u53 Z2754 53),Z7181,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3718,Z7823,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4080 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1118 86),(R (R Z5367 u90 90) u103 103),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6474,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7412,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z345 4),Z4480,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1347,Z5523,Z1347,Z1347⟩,⟨Z2348,Z6682,Z2348,Z2348⟩,⟨Z3258,Z7584,Z3258,Z3258⟩⟩,⟨⟨(R u78 (R u74 Z697 74) 78),(R Z4951 u90 90),(R u78 (R u74 Z697 74) 78),(R u78 (R u74 Z697 74) 78)⟩,⟨Z1594,(R Z5743 u103 103),Z1594,Z1594⟩,⟨Z2672,Z6920,Z2672,Z2672⟩,⟨Z3548,(R Z7718 u40 40),Z3548,Z3548⟩⟩,⟨⟨(R u86 Z897 86),(R Z5224 u103 103),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1834 4),Z6086,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2806,(R Z7201 u64 64),Z2806,Z2806⟩,⟨Z3759,(R Z7851 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4212 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,(R Z5411 u90 90),Z1151,Z1151⟩,⟨Z2198,(R Z6532 u64 64),Z2198,Z2198⟩,⟨(R u124 Z3083 124),Z7436,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z499,Z4600,Z499,Z499⟩,⟨Z1450,Z5557,Z1450,Z1450⟩,⟨Z2443,Z6749,Z2443,Z2443⟩,⟨Z3341,(R Z7629 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z732,Z4974,Z732,Z732⟩,⟨(R u32 Z1618 32),Z5826,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u124 Z2707 124),(R Z6968 u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3593,(R Z7747 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z966,(R Z5260 u103 103),Z966,Z966⟩,⟨(R u117 Z1903 117),Z6254,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),Z7239,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4284 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1180,(R Z5450 u91 91),Z1180,Z1180⟩,⟨Z2235,(R Z6566 u64 64),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7462 u40 40),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z599,Z4692,Z599,Z599⟩,⟨Z1498,Z5586,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6822,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3422,Z7656,Z3422,Z3422⟩⟩,⟨⟨Z749,Z5027,Z749,Z749⟩,⟨Z1712,Z5871,Z1712,Z1712⟩,⟨(R u117 Z2737 117),(R Z7006 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3641,(R Z7782 u40 40),Z3641,Z3641⟩⟩,⟨⟨(R u68 Z1002 68),Z5303,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1961,Z6342,Z1961,Z1961⟩,⟨Z2898,(R Z7281 u40 40),Z2898,Z2898⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3898,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R Z5336 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2077 u103 103) u112 112),Z6418,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u57 Z2927 57),(R Z7356 u40 40),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z309,Z4388,Z309,Z309⟩,⟨(R u121 Z1279 121),(R Z5487 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2320,(R Z6650 u64 64),Z2320,Z2320⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7530 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z4935,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R u32 Z1563 32),Z5701,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2635,Z6901,Z2635,Z2635⟩,⟨Z3500,Z7693,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),(R Z5204 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,Z6034,Z1799,Z1799⟩,⟨(R u53 Z2759 53),Z7188,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3726,(R (R Z7831 u47 47) u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4104,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u86 Z1125 86),(R Z5386 u90 90),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u106 Z2164 106),(R Z6490 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3010 57),(R Z7422 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4505,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1363,Z5528,Z1363,Z1363⟩,⟨(R u48 Z2362 48),(R Z6692 u47 47),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u124 Z3291 124),(R Z7594 u47 47),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z707,(R Z4957 u91 91),Z707,Z707⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5752 u103 103),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2690 u60 60),(R Z6931 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3566,(R (R Z7722 u40 40) u64 64),Z3566,Z3566⟩⟩,⟨⟨Z926,Z5230,Z926,Z926⟩,⟨(R u68 Z1853 68),(R Z6099 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2810 53),Z7218,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4224,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1160,(R Z5419 u91 91),Z1160,Z1160⟩,⟨(R Z2215 u47 47),Z6538,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3088 124),(R Z7443 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z515,Z4608,Z515,Z515⟩,⟨Z1469,Z5562,Z1469,Z1469⟩,⟨(R Z2450 u112 112),(R Z6773 u40 40),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3355,(R Z7637 u40 40),Z3355,Z3355⟩⟩,⟨⟨Z736,(R Z4991 u103 103),Z736,Z736⟩,⟨(R (R u32 Z1629 32) u64 64),Z5831,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z6981 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3613,(R (R Z7756 u40 40) u47 47),Z3613,Z3613⟩⟩,⟨⟨Z970,(R Z5267 u103 103),Z970,Z970⟩,⟨(R u117 Z1917 117),Z6302,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2881 u64 64),Z7246,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3823⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z4296 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1191 32),(R (R Z5456 u91 91) u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2239,(R Z6578 u40 40),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7473 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4713,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1504 32),(R Z5661 u103 103),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6832,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3428,(R Z7661 u40 40),Z3428,Z3428⟩⟩,⟨⟨Z753,Z5035,Z753,Z753⟩,⟨(R Z1738 u42 42),Z5966,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2741 117),(R Z7021 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3649,(R Z7788 u47 47),Z3649,Z3649⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5313 u90 90) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1966,Z6354,Z1966,Z1966⟩,⟨Z2904,(R Z7289 u64 64),Z2904,Z2904⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z5321 u90 90) u91 91),Z1023,Z1023⟩,⟨Z1975,Z6374,Z1975,Z1975⟩,⟨Z2909,Z7300,Z2909,Z2909⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4328 u91 91) u103 103),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1211 86),(R (R Z5463 u91 91) u103 103),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u48 Z2249 48),Z6602,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3179 u64 64),(R (R Z7478 u40 40) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4731,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5678,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2582,(R Z6847 u64 64),Z2582,Z2582⟩,⟨Z3446,(R Z7674 u40 40),Z3446,Z3446⟩⟩,⟨⟨Z758,Z5047,Z758,Z758⟩,⟨Z1750,Z5989,Z1750,Z1750⟩,⟨(R u117 Z2747 117),(R Z7030 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3677,(R Z7796 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z88,(R Z4060 u90 90),Z88,Z88⟩,⟨(R u86 Z1104 86),(R Z5355 u90 90),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2083,(R Z6448 u64 64),Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R (R Z7385 u40 40) u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z330 u103 103),Z4407,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1303,(R Z5499 u91 91),Z1303,Z1303⟩,⟨Z2334,(R (R Z6662 u40 40) u47 47),Z2334,Z2334⟩,⟨Z3243,(R (R Z7556 u40 40) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z4941 u90 90) u103 103),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1568,(R Z5723 u103 103),Z1568,Z1568⟩,⟨Z2661,Z6909,Z2661,Z2661⟩,⟨Z3536,Z7703,Z3536,Z3536⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5211 u91 91) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u103 103),Z6058,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7193,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3735,(R (R Z7839 u40 40) u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4115,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1132,(R Z5393 u90 90),Z1132,Z1132⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6502,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u57 Z3015 57),(R Z7428 u40 40),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4524 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1399 32),(R Z5537 u103 103),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u78 Z2384 78),(R (R Z6705 u47 47) u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3317,(R Z7604 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z716,(R Z4964 u91 91),Z716,Z716⟩,⟨(R u32 Z1607 32),Z5805,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2698,Z6939,Z2698,Z2698⟩,⟨Z3577,Z7734,Z3577,Z3577⟩⟩,⟨⟨Z941,Z5249,Z941,Z941⟩,⟨(R u68 Z1862 68),Z6194,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),Z7227,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4248,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1169,(R Z5427 u91 91),Z1169,Z1169⟩,⟨Z2224,Z6549,Z2224,Z2224⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7450 u47 47),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4636,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1474,Z5575,Z1474,Z1474⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z6787 u40 40),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3375,Z7643,Z3375,Z3375⟩⟩,⟨⟨Z741,Z5001,Z741,Z741⟩,⟨(R u1 Z1674 1),Z5855,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2726 53),(R Z6991 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3619,(R Z7763 u47 47),Z3619,Z3619⟩⟩,⟨⟨(R u4 Z982 4),Z5287,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1944,Z6316,Z1944,Z1944⟩,⟨Z2891,Z7261,Z2891,Z2891⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1041 53),(R (R Z5326 u90 90) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z1998 u40 40) u47 47),Z6402,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u57 Z2916 57),(R Z7306 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z281,(R Z4356 u91 91),Z281,Z281⟩,⟨(R u86 Z1221 86),(R Z5477 u91 91),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u124 Z2276 124),(R Z6618 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3183,(R (R Z7487 u47 47) u64 64),Z3183,Z3183⟩⟩,⟨⟨Z641,Z4923,Z641,Z641⟩,⟨(R u32 Z1556 32),Z5683,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2607 u122 122),(R Z6869 u40 40),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3467,(R Z7681 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z5056,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1765,Z6002,Z1765,Z1765⟩,⟨(R u117 Z2751 117),Z7173,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3684,(R Z7819 u40 40),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4067,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1114 86),(R Z5361 u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2102 57),Z6458,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),Z7400,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4472 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1313 u10 10),(R Z5505 u91 91),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2345,(R (R Z6670 u40 40) u64 64),Z2345,Z2345⟩,⟨Z3247,(R Z7577 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z694 78),(R Z4947 u90 90),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1572,(R Z5739 u103 103),Z1572,Z1572⟩,⟨Z2666,(R Z6914 u47 47),Z2666,Z2666⟩,⟨Z3542,Z7710,Z3542,Z3542⟩⟩,⟨⟨(R Z887 u22 22),(R Z5220 u91 91),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1827 4),Z6074,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),Z7198,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3741,(R Z7845 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4196 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1141,(R Z5406 u90 90),Z1141,Z1141⟩,⟨Z2189,(R Z6524 u47 47),Z2189,Z2189⟩,⟨(R u121 Z3036 121),(R Z7433 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4548 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),Z5551,(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96)⟩,⟨(R u78 Z2394 78),(R Z6712 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3331,(R (R Z7622 u40 40) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z728 u47 47),Z4970,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1612 32),Z5813,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u124 Z2703 124),Z6944,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3586,Z7739,Z3586,Z3586⟩⟩,⟨⟨Z950,Z5256,Z950,Z950⟩,⟨(R u53 Z1874 53),(R Z6232 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2836 117),(R Z7235 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4268 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,(R Z5445 u91 91),Z1177,Z1177⟩,⟨Z2232,Z6562,Z2232,Z2232⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7458 u47 47),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4648,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,Z5580,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6818,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,(R Z7649 u47 47),Z3384,Z3384⟩⟩,⟨⟨Z746,(R Z5010 u103 103),Z746,Z746⟩,⟨(R u65 Z1700 65),Z5862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2732 53),(R Z7000 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3635,(R Z7776 u40 40),Z3635,Z3635⟩⟩,⟨⟨(R u4 Z989 4),Z5298,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1951,Z6330,Z1951,Z1951⟩,⟨Z2895,(R Z7277 u64 64),Z2895,Z2895⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5332 u90 90),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2003 u47 47),Z6412,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2921 57),(R Z7342 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z302,Z4375,Z302,Z302⟩,⟨(R u57 Z1239 57),(R Z5483 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2316 u47 47),Z6638,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3207 u122 122),(R Z7516 u40 40),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u78 Z681 78),Z4929,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1560 32),Z5697,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2613,(R (R Z6873 u40 40) u64 64),Z2613,Z2613⟩,⟨Z3493,(R Z7687 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z811,(R Z5200 u90 90),Z811,Z811⟩,⟨Z1782,(R Z6018 u47 47),Z1782,Z1782⟩,⟨(R u53 Z2755 53),(R Z7182 u40 40),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3719,(R Z7826 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4088,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1119 86),(R (R Z5371 u90 90) u103 103),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u121 Z2121 121),Z6478,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2951 57),(R Z7417 u40 40),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4484,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1349,Z5524,Z1349,Z1349⟩,⟨(R u48 Z2350 48),(R Z6685 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3259,Z7586,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z702 78),(R Z4952 u91 91),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1595,(R Z5745 u103 103),Z1595,Z1595⟩,⟨Z2673,Z6923,Z2673,Z2673⟩,⟨Z3550,(R Z7719 u40 40),Z3550,Z3550⟩⟩,⟨⟨(R u86 Z903 86),Z5226,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1838 4),Z6094,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),Z7204,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3760⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z4217,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1153,(R Z5413 u90 90),Z1153,Z1153⟩,⟨Z2204,Z6533,Z2204,Z2204⟩,⟨(R u124 Z3084 124),(R Z7438 u40 40),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z505,Z4604,Z505,Z505⟩,⟨Z1455,Z5558,Z1455,Z1455⟩,⟨Z2446,Z6752,Z2446,Z2446⟩,⟨Z3351,Z7633,Z3351,Z3351⟩⟩,⟨⟨Z733,Z4975,Z733,Z733⟩,⟨(R u32 Z1620 32),Z5827,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u124 Z2709 124),(R Z6970 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3594,(R Z7753 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R Z967 u91 91),(R Z5263 u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1905 117),Z6262,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2857 u103 103),Z7240,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3801⟩⟩,⟨⟨⟨Z225,(R Z4289 u90 90),Z225,Z225⟩,⟨Z1181,(R Z5452 u91 91),Z1181,Z1181⟩,⟨Z2236,(R Z6568 u64 64),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7466,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z615,Z4696,Z615,Z615⟩,⟨Z1499,(R Z5654 u103 103),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6823 u40 40),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,(R Z7657 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z750,Z5028,Z750,Z750⟩,⟨(R Z1734 u42 42),Z5914,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2738 117),(R Z7008 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3642,(R Z7783 u40 40),Z3642,Z3642⟩⟩,⟨⟨(R u68 Z1004 68),Z5305,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1962,(R Z6346 u64 64),Z1962,Z1962⟩,⟨Z2899,(R (R Z7282 u40 40) u64 64),Z2899,Z2899⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3966,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u117 Z1064 117),(R Z5338 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6422,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2928 57),(R Z7361 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z315,Z4392,Z315,Z315⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5494 u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R Z2321 u47 47),(R Z6652 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3233 u64 64),(R Z7538 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z4936,(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨Z1564,Z5703,Z1564,Z1564⟩,⟨Z2639,Z6902,Z2639,Z2639⟩,⟨Z3501,(R Z7694 u47 47),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R Z5206 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z6042,Z1805,Z1805⟩,⟨(R u53 Z2761 53),Z7189,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3727,(R Z7833 u40 40),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4105,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1126 86),(R Z5388 u90 90),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z6492 u64 64),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 Z3011 57),Z7423,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4507,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1364,Z5530,Z1364,Z1364⟩,⟨(R u106 Z2379 106),Z6694,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3292,(R Z7596 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z708,(R Z4958 u91 91),Z708,Z708⟩,⟨(R (R Z1602 u91 91) u96 96),Z5792,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2692 u60 60),Z6933,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3568,(R Z7727 u47 47),Z3568,Z3568⟩⟩,⟨⟨Z932,Z5231,Z932,Z932⟩,⟨(R u68 Z1854 68),(R Z6100 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),(R Z7221 u40 40),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4232,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1161,(R (R Z5420 u91 91) u103 103),Z1161,Z1161⟩,⟨Z2217,Z6541,Z2217,Z2217⟩,⟨(R u124 Z3095 124),Z7444,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z517,Z4616,Z517,Z517⟩,⟨Z1470,Z5564,Z1470,Z1470⟩,⟨(R (R Z2451 u103 103) u112 112),Z6781,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3357,Z7639,Z3357,Z3357⟩⟩,⟨⟨Z737,Z4993,Z737,Z737⟩,⟨(R (R u32 Z1630 32) u64 64),Z5833,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2722 53),Z6984,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3614,(R Z7757 u40 40),Z3614,Z3614⟩⟩,⟨⟨(R u4 Z973 4),Z5277,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1919 u103 103),Z6306,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7248,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z253 u14 14) u22 22),(R Z4300 u90 90),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u32 Z1200 32),(R (R Z5458 u91 91) u103 103),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2240,(R Z6592 u47 47),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7474 u40 40),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4715,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1507,(R Z5662 u103 103),Z1507,Z1507⟩,⟨Z2560,(R Z6833 u40 40),Z2560,Z2560⟩,⟨Z3430,Z7665,Z3430,Z3430⟩⟩,⟨⟨Z754,Z5042,Z754,Z754⟩,⟨(R u106 Z1743 106),Z5970,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2742 117),(R Z7022 u40 40),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3651,(R Z7790 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5315 u90 90) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,Z6358,Z1971,Z1971⟩,⟨Z2905,(R (R Z7291 u47 47) u64 64),Z2905,Z2905⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1036 53),(R (R Z5322 u90 90) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1976,(R Z6378 u40 40),Z1976,Z1976⟩,⟨Z2910,(R Z7301 u40 40),Z2910,Z2910⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4336 u91 91),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1212 86),(R Z5473 u91 91),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6606 u40 40),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R Z3180 u64 64),(R Z7482 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4732,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1553,Z5679,Z1553,Z1553⟩,⟨Z2583,(R Z6850 u40 40),Z2583,Z2583⟩,⟨Z3462,(R (R Z7675 u40 40) u47 47),Z3462,Z3462⟩⟩,⟨⟨(R u32 Z764 32),Z5049,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u106 Z1752 106),Z5990,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2748 117),(R Z7031 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3680,(R (R Z7805 u40 40) u47 47),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4061 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1105 86),(R Z5357 u90 90),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 Z2095 57),Z6450,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z7386 u40 40),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z332 u103 103),Z4408,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R Z1309 u10 10),(R Z5501 u91 91),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2336,(R (R Z6664 u40 40) u47 47),Z2336,Z2336⟩,⟨Z3244,Z7567,Z3244,Z3244⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),(R Z4943 u90 90),(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨Z1569,(R Z5726 u103 103),Z1569,Z1569⟩,⟨Z2662,Z6910,Z2662,Z2662⟩,⟨Z3538,(R Z7704 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z859,(R Z5214 u91 91),Z859,Z859⟩,⟨(R Z1817 u103 103),Z6061,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2784 117),Z7194,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3737,(R (R Z7840 u40 40) u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4116,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R Z5395 u90 90),Z1134,Z1134⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6506,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7430,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4532 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1405 32),(R Z5538 u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u106 Z2391 106),(R (R Z6706 u47 47) u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3319,(R Z7617 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z717,(R Z4965 u91 91),Z717,Z717⟩,⟨(R u32 Z1608 32),Z5806,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2699,(R Z6940 u40 40),Z2699,Z2699⟩,⟨Z3578,(R Z7735 u40 40),Z3578,Z3578⟩⟩,⟨⟨Z942,Z5250,Z942,Z942⟩,⟨(R u68 Z1863 68),Z6202,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2822 53),Z7229,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4252,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1172,(R Z5429 u91 91),Z1172,Z1172⟩,⟨Z2226,Z6553,Z2226,Z2226⟩,⟨(R u124 (R Z3100 u122 122) 124),(R Z7452 u64 64),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4641,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1475,Z5576,Z1475,Z1475⟩,⟨(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),Z6798,(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u47 47) 48) u64 64)⟩,⟨Z3376,Z7644,Z3376,Z3376⟩⟩,⟨⟨Z743,(R Z5003 u103 103),Z743,Z743⟩,⟨(R u65 Z1689 65),Z5856,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),Z6992,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3620,(R Z7765 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z984 4),Z5288,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1945 u40 40),Z6318,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2892,(R Z7262 u47 47),Z2892,Z2892⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),(R Z5328 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z1999 u40 40) u47 47),Z6406,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u57 Z2917 57),Z7334,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z290,(R Z4364 u91 91),Z290,Z290⟩,⟨(R u86 Z1224 86),(R Z5479 u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6626 u64 64),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3200,Z7501,Z3200,Z3200⟩⟩,⟨⟨(R Z651 u73 73),Z4925,(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u32 Z1557 32),Z5685,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2608 u122 122),(R Z6870 u40 40),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3488,(R Z7682 u47 47),Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5194 u90 90),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1771,(R Z6006 u40 40),Z1771,Z1771⟩,⟨(R u117 Z2752 117),Z7176,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3686,(R (R Z7820 u40 40) u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4068,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1116 86),(R Z5362 u90 90),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6462,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2943 121),(R Z7405 u40 40),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4477,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1344,(R Z5508 u91 91),Z1344,Z1344⟩,⟨Z2346,(R (R Z6671 u40 40) u64 64),Z2346,Z2346⟩,⟨Z3256,Z7578,Z3256,Z3256⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R Z4948 u90 90),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1573,(R Z5741 u103 103),Z1573,Z1573⟩,⟨Z2667,(R Z6916 u64 64),Z2667,Z2667⟩,⟨Z3543,Z7714,Z3543,Z3543⟩⟩,⟨⟨Z888,(R Z5221 u91 91),Z888,Z888⟩,⟨(R u4 Z1828 4),(R Z6078 u40 40),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7199 u47 47),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3756,(R (R Z7847 u47 47) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4200,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1143,(R Z5407 u90 90),Z1143,Z1143⟩,⟨Z2191,Z6526,Z2191,Z2191⟩,⟨(R u121 Z3037 121),Z7434,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4552 u103 103),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1447,Z5554,Z1447,Z1447⟩,⟨Z2439,(R Z6725 u40 40),Z2439,Z2439⟩,⟨Z3337,(R Z7626 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z729 u47 47),Z4971,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1614 32),Z5816,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2704,(R Z6945 u64 64),Z2704,Z2704⟩,⟨Z3589,(R Z7740 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z956,Z5257,Z956,Z956⟩,⟨(R u53 Z1879 53),Z6234,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2843 117),(R Z7237 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4272 u90 90) u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,(R Z5446 u91 91),Z1178,Z1178⟩,⟨Z2233,Z6564,Z2233,Z2233⟩,⟨Z3105,(R Z7460 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z564 4),Z4676,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,Z5582,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6819,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,(R Z7651 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z747,(R Z5011 u103 103),Z747,Z747⟩,⟨(R u65 Z1703 65),Z5864,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2735 53),(R Z7003 u40 40),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3637,Z7778,Z3637,Z3637⟩⟩,⟨⟨(R u4 Z990 4),Z5301,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,Z6334,Z1954,Z1954⟩,⟨Z2896,(R Z7279 u40 40),Z2896,Z2896⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5334 u90 90),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2068,Z6414,Z2068,Z2068⟩,⟨(R u57 Z2922 57),(R Z7347 u40 40),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z303,Z4376,Z303,Z303⟩,⟨(R u57 Z1242 57),(R Z5484 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2318 u47 47),(R Z6642 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3209 u122 122),Z7520,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u78 Z682 78),Z4932,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1561 32),Z5698,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2623,(R Z6880 u64 64),Z2623,Z2623⟩,⟨Z3495,Z7688,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z814 1),(R Z5202 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z6022,Z1789,Z1789⟩,⟨(R u53 Z2756 53),(R Z7185 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3721,(R Z7827 u47 47),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4092,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u86 Z1123 86),(R (R Z5372 u90 90) u103 103),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 Z2123 121),Z6486,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),(R Z7420 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4496,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1358,Z5526,Z1358,Z1358⟩,⟨(R u48 Z2351 48),(R Z6686 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3260,Z7588,Z3260,Z3260⟩⟩,⟨⟨Z705,(R Z4954 u91 91),Z705,Z705⟩,⟨Z1599,(R Z5748 u103 103),Z1599,Z1599⟩,⟨Z2678,Z6925,Z2678,Z2678⟩,⟨Z3563,(R (R Z7720 u40 40) u47 47),Z3563,Z3563⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z5227,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u68 Z1848 68),(R Z6097 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),(R Z7209 u40 40),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3761⟩⟩,⟨⟨⟨Z175,Z4219,Z175,Z175⟩,⟨Z1155,(R Z5414 u90 90),Z1155,Z1155⟩,⟨Z2209,Z6534,Z2209,Z2209⟩,⟨(R u124 Z3085 124),(R Z7441 u47 47),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z512,Z4605,Z512,Z512⟩,⟨Z1461,Z5560,Z1461,Z1461⟩,⟨(R (R Z2448 u103 103) u112 112),Z6753,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3352,Z7634,Z3352,Z3352⟩⟩,⟨⟨Z734,Z4977,Z734,Z734⟩,⟨(R u32 Z1623 32),Z5828,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 Z2710 124),Z6973,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3595,(R Z7754 u40 40),Z3595,Z3595⟩⟩,⟨⟨(R Z968 u91 91),(R Z5264 u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1907 117),Z6294,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2859,(R Z7242 u40 40),Z2859,Z2859⟩,Z3803⟩⟩,⟨⟨⟨Z228,(R Z4291 u90 90),Z228,Z228⟩,⟨Z1182,(R Z5453 u91 91),Z1182,Z1182⟩,⟨Z2237,Z6570,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7468 u40 40),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨Z1500,(R Z5655 u103 103),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6828 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3425,(R Z7659 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z751,Z5032,Z751,Z751⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨(R u117 Z2739 117),(R Z7015 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3644,(R Z7785 u40 40),Z3644,Z3644⟩⟩,⟨⟨(R u68 Z1006 68),Z5308,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,(R Z6348 u64 64),Z1963,Z1963⟩,⟨Z2902,(R Z7286 u64 64),Z2902,Z2902⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4056,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5339 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6426 u40 40),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2929 57),(R Z7364 u40 40),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z321,Z4400,Z321,Z321⟩,⟨Z1290,(R Z5495 u91 91),Z1290,Z1290⟩,⟨Z2322,(R Z6654 u40 40),Z2322,Z2322⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7540 u40 40),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4937 u90 90) u91 91),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1565,Z5704,Z1565,Z1565⟩,⟨Z2649,Z6905,Z2649,Z2649⟩,⟨Z3503,(R Z7696 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),(R Z5207 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u103 103),Z6046,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2780 117),Z7190,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3729,(R (R Z7834 u40 40) u47 47),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4107,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1127 86),(R Z5389 u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6493,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u57 Z3012 57),Z7424,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4508,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1367,Z5531,Z1367,Z1367⟩,⟨(R u106 Z2380 106),(R Z6697 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u124 Z3295 124),(R Z7599 u40 40),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z710,(R Z4960 u91 91),Z710,Z710⟩,⟨(R Z1603 u96 96),Z5794,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2693,Z6934,Z2693,Z2693⟩,⟨Z3570,(R Z7729 u64 64),Z3570,Z3570⟩⟩,⟨⟨Z935,Z5233,Z935,Z935⟩,⟨(R u68 Z1857 68),Z6174,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),Z7223,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4236,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1163,(R Z5423 u91 91),Z1163,Z1163⟩,⟨Z2220,Z6544,Z2220,Z2220⟩,⟨(R u124 Z3096 124),Z7446,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z518,Z4620,Z518,Z518⟩,⟨Z1471,Z5565,Z1471,Z1471⟩,⟨(R (R Z2452 u103 103) u112 112),Z6782,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3359,(R Z7640 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z738,Z4994,Z738,Z738⟩,⟨(R (R u32 Z1631 32) u64 64),Z5834,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2723 53),(R Z6986 u40 40),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3615,(R (R Z7758 u40 40) u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u4 Z976 4),Z5281,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,Z6309,Z1924,Z1924⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7251 u40 40),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u22 22),(R Z4308 u90 90),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u32 Z1202 32),(R (R Z5459 u91 91) u103 103),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2241,Z6594,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7475 u40 40),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4716,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1513 32),Z5672,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2571,(R Z6836 u47 47),Z2571,Z2571⟩,⟨Z3441,(R Z7666 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z755,Z5043,Z755,Z755⟩,⟨Z1744,Z5974,Z1744,Z1744⟩,⟨(R u117 Z2743 117),(R Z7023 u40 40),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3671,(R Z7791 u47 47),Z3671,Z3671⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5316 u90 90) u91 91) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,Z6361,Z1972,Z1972⟩,⟨Z2906,Z7294,Z2906,Z2906⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35519 ok35519)
