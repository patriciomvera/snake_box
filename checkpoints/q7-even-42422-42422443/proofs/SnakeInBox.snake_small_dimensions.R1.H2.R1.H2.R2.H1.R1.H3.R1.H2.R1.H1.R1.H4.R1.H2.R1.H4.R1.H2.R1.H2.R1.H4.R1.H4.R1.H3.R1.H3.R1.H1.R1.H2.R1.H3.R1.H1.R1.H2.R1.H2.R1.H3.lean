import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s32703 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227993) (lf 891797393312579610) (lf 90117)) (node (lf 1335331) (lf 139651667558428) (lf 1335331) (lf 1335331)) (node (lf 130306155323589) (lf 963872580610670650) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958115) (lf 127558584352872) (lf 1958115) (lf 1958115))) (node (node (lf 1253521) (lf 98959536390151) (lf 107756703416352) (lf 1253521)) (node (lf 33538393350181) (lf 1134993975837900830) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510599237843) (lf 981901273710936148) (lf 121510599237843) (lf 121510599237843)) (node (lf 1728691) (lf 666610812324053006) (lf 1728691) (lf 1728691))) (node (node (lf 114358941237388) (lf 1008908577555300359) (lf 14898659376) (lf 114358941237388)) (node (lf 31339772796951) (lf 954857684640317484) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622509721) (lf 1022407285298987028) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227907) (lf 990910674807488526) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 1035914782559158300) (lf 1269787) (lf 1269787)) (node (lf 7822338331541218279556) (lf 1144026467618357300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321425) (lf 1044959919126413348) (lf 15101321425) (lf 15101321425)) (node (lf 3522863) (lf 990910675210141716) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1204357) (lf 3375461) (lf 936833390257602586) (lf 1204357)) (node (lf 99517413531813) (lf 117654455762972) (lf 99517413531813) (lf 99517413531813)) (node (lf 12322920481182758551622) (lf 1144034164602519610) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389501005) (lf 999880490532110348) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403045515) (lf 810734803271188510) (lf 1044943972181000224) (lf 10403045515)) (node (lf 1433647) (lf 9298077834343338311710) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 139652338843734) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 138554908508340) (lf 990874390923231246) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 14161240211) (lf 138547525812302) (lf 127558113624120) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 9297969756748374245422) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 124804636540950) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7674539170375017906196) (lf 3244301) (lf 3244301))) (node (node (lf 837756402512576650) (lf 95661135872028) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1035945575462789254) (lf 9298194940028278063156) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 107598678076773038304280612) (lf 114357464334384) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309881) (lf 82466593570838) (lf 3309881) (lf 3309881)))) (node (node (node (lf 303109) (lf 3285391) (lf 999917874867535898) (lf 303109)) (node (lf 1035920284480454790) (lf 1135033558256893980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 123159329734856) (lf 8265096220299510841420) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017630382) (lf 999883789067042828) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 774698310208405636) (lf 1008900883457245228) (lf 120957285367844) (lf 774698310208405636)) (node (lf 1466419) (lf 1008893184661258270) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 124807724097604) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862825528) (lf 936826793187606542) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 954862087250813060) (lf 1008926172224684122) (lf 999907982081310788) (lf 954862087250813060)) (node (lf 11658900734476825231388) (lf 8265060175009817395246) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1008927827197329612) (lf 1022425977399590938) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3211543) (lf 7231862348601457147924) (lf 3211543) (lf 3211543))) (node (node (lf 10477894764999764770828) (lf 954862082686615580) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15638012103) (lf 119852807864374) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 124809065988156) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260741) (lf 8560036930209727168534) (lf 3260741) (lf 3260741)))) (node (node (node (lf 139271) (lf 3449251) (lf 122056931065888) (lf 139271)) (node (lf 15637749925) (lf 783713203292323870) (lf 15637749925) (lf 15637749925)) (node (lf 14698586323) (lf 1008922871206674510) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 76969840869388) (lf 811059) (lf 811059))) (node (node (lf 783713206245908614) (lf 98964972798004) (lf 972868784883204134) (lf 783713206245908614)) (node (lf 33538930286629) (lf 837764092583657516) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 1022401787338113038) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347516) (lf 936826793187803150) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963857191810515078) (lf 17046757476) (lf 8560262142076933308496) (lf 963857191810515078)) (node (lf 13624729795) (lf 139649654489134) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161194654) (lf 118753900298272) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3244321) (lf 882786895388966932) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 102259816349724) (lf 14966579355) (lf 14966579355)) (node (lf 14698520779) (lf 1135030259721961526) (lf 14698520779) (lf 14698520779)) (node (lf 128108541313192) (lf 972891875365814352) (lf 128108541313192) (lf 128108541313192)) (node (lf 3244369) (lf 1044917583901851670) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 90119) (lf 3391835) (lf 122056125710362) (lf 90119)) (node (lf 11208532131) (lf 123151745400860) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323533) (lf 1135009369000886330) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 639588116927201292) (lf 1859755) (lf 1859755))) (node (node (lf 1646745) (lf 9060335644) (lf 14764441632) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 7896044219945569435678) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510599237829) (lf 8486511196778003169364) (lf 121510599237829) (lf 121510599237829)) (node (lf 958565) (lf 7674512145478718750734) (lf 958565) (lf 958565))) (node (node (lf 3422724115) (lf 139650459451399) (lf 1044943972181000240) (lf 3422724115)) (node (lf 11437512781245968695318) (lf 139649520091180) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1008925627905638552) (lf 124804502355988) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3449251) (lf 1044957168870948878) (lf 3449251) (lf 3449251))) (node (node (lf 50031738724379) (lf 810742494416699420) (lf 50031738724379) (lf 50031738724379)) (node (lf 954875284611965060) (lf 7896161325630509187124) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15101272273) (lf 1022424878693253158) (lf 15101272273) (lf 15101272273)) (node (lf 3260721) (lf 1044957169273602068) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1204359) (lf 3506533) (lf 1044919782925107226) (lf 1204359)) (node (lf 810742502000967812) (lf 1008926169741606940) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12322920480632667160590) (lf 1144037463137452090) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980484269) (lf 675616913140924428) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624369291) (lf 86870478929950) (lf 1044949469739221024) (lf 13624369291)) (node (lf 11142328842871013457958) (lf 1008893184392675358) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 48934106587207) (lf 139652607279194) (lf 48934106587207) (lf 48934106587207)) (node (lf 974903) (lf 693632411698937870) (lf 974903) (lf 974903))) (node (node (lf 46731190542357) (lf 1008922871206674439) (lf 122058944577596) (lf 46731190542357)) (node (lf 1126002723126591642) (lf 139649654112302) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029609626) (lf 1022435872735952918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 738671705165398036) (lf 3162383) (lf 3162383))) (node (node (lf 981886983751221386) (lf 954858784151683100) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5436416071) (lf 954865381221548086) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 6644269112) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 936831191234117654) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 3457393) (lf 90163711868960) (lf 1351813)) (node (lf 2751782949) (lf 774706000950558750) (lf 2751782949) (lf 2751782949)) (node (lf 123159329702032) (lf 1144031966787190860) (lf 123159329702032) (lf 123159329702032)) (node (lf 1657385143260479568) (lf 76969572302860) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1171471) (lf 810743599364210734) (lf 120957285400612) (lf 1171471)) (node (lf 3691405347) (lf 1134993975838277662) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631495) (lf 1022407284762116108) (lf 122609976631495) (lf 122609976631495)) (node (lf 1024123) (lf 999889286759481358) (lf 1024123) (lf 1024123))) (node (node (lf 84022336846697872777953286) (lf 123154362826848) (lf 8560262135479863541828) (lf 84022336846697872777953286)) (node (lf 1433759) (lf 1135002771931119662) (lf 1433759) (lf 1433759)) (node (lf 1135030266232471756) (lf 124809334964250) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326231) (lf 747678905762365460) (lf 3326231) (lf 3326231))) (node (node (lf 18144022454295) (lf 98962757812252) (lf 18144022454295) (lf 18144022454295)) (node (lf 14564335817) (lf 17046290486) (lf 14564335817) (lf 14564335817)) (node (lf 57731273498697) (lf 127558583386172) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227975) (lf 972859988790083606) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335897) (lf 3219847) (lf 107756703318048) (lf 335897)) (node (lf 3154468899) (lf 810734797969588254) (lf 3154468899) (lf 3154468899)) (node (lf 14430134467) (lf 117654455763022) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 76969840934924) (lf 2007267) (lf 2007267))) (node (node (lf 2214731791) (lf 139650056749063) (lf 8560226090190170095654) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 94564711317548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 124804099604494) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783967) (lf 936826793187835918) (lf 17114783967) (lf 17114783967))) (node (node (lf 3825410071) (lf 139653412872294) (lf 122060556402776) (lf 3825410071)) (node (lf 1613893) (lf 963869282075590708) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 16846127136) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 120956211658772) (lf 3309861) (lf 3309861))) (node (node (lf 14966579343) (lf 1008908577555300380) (lf 14966579343) (lf 14966579343)) (node (lf 1679437) (lf 17046470710) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 120960238706768) (lf 893003) (lf 893003)) (node (lf 3375445) (lf 990906277297782806) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3539291) (lf 7674593216869081333786) (lf 155659)) (node (lf 12013854883) (lf 17046290460) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132676) (lf 8486457139288823463994) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 666609712812425228) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 126450682527751) (lf 936856480001851424) (lf 1006739467)) (node (lf 95119232770189) (lf 8486340030305348829214) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 1135023662652227668) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566549) (lf 8559955861018387841038) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 139651668025420) (lf 14899970096) (lf 10134659219)) (node (lf 3825655849) (lf 1144034163662995500) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 124809334915092) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 7674521155976508391444) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 954857684640038940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98530627489893313900199942) (lf 1144031965176578100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 124809335062566) (lf 843875) (lf 843875)) (node (lf 3424565) (lf 693636809745448982) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3424615) (lf 990900780007997466) (lf 1335435)) (node (lf 56628540137507) (lf 139652607197212) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465225) (lf 9298194943326812946490) (lf 5436465225) (lf 5436465225)) (node (lf 909391) (lf 999881590043754508) (lf 909391) (lf 909391))) (node (node (lf 42333143965709) (lf 86870479110174) (lf 14899970080) (lf 42333143965709)) (node (lf 11745419407) (lf 9298113863140357341214) (lf 11745419407) (lf 11745419407)) (node (lf 12618104419557713788950) (lf 1135030259721994336) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783975) (lf 990876589946519566) (lf 17114783975) (lf 17114783975))) (node (node (lf 83418980840614172431630340) (lf 139652204912724) (lf 122059749982268) (lf 83418980840614172431630340)) (node (lf 33539064438813) (lf 7896044228741662457902) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977997) (lf 1044959918186889238) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326223) (lf 882786895388737556) (lf 3326223) (lf 3326223))) (node (node (lf 33537319477275) (lf 95664222879772) (lf 33537319477275) (lf 33537319477275)) (node (lf 5973286981) (lf 139650459451446) (lf 5973286981) (lf 5973286981)) (node (lf 135805324288199) (lf 124808529051704) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244349) (lf 1044917583901622294) (lf 3244349) (lf 3244349)))) (node (node (node (lf 188423) (lf 3359091) (lf 120957285204000) (lf 188423)) (node (lf 3288670245) (lf 9297933719155262193694) (lf 3288670245) (lf 3288670245)) (node (lf 6107603027) (lf 1144037464345411660) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 972854491231813644) (lf 974965) (lf 974965))) (node (node (lf 43433863667727) (lf 1035923580733145134) (lf 990906278237306916) (lf 43433863667727)) (node (lf 12550840499) (lf 7822203208151649861676) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 124803965485068) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 7969741115451901263886) (lf 2089211) (lf 2089211))) (node (node (lf 87421443301523) (lf 139653010219104) (lf 8560226107782356140102) (lf 87421443301523)) (node (lf 17114292383) (lf 9298113871936450363438) (lf 17114292383) (lf 17114292383)) (node (lf 140202833862871) (lf 124805575901216) (lf 140202833862871) (lf 140202833862871)) (node (lf 3490077) (lf 120956211560468) (lf 3490077) (lf 3490077))) (node (node (lf 1288047087694594070) (lf 102258474139676) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 1663051) (lf 139652204494902) (lf 1663051) (lf 1663051)) (node (lf 860261) (lf 124809335308356) (lf 860261) (lf 860261)) (node (lf 3391821) (lf 972859988790149142) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1187975) (lf 3441021) (lf 14898561056) (lf 1187975)) (node (lf 11745468587) (lf 837756396002263070) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 139652607197262) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 972854491232043020) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 138546787041285) (lf 114354578456624) (lf 3288473613)) (node (lf 134702322458773) (lf 7896044227642150830124) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385241) (lf 936826794463068174) (lf 5973385241) (lf 5973385241)) (node (lf 2089183) (lf 1044913185855340558) (lf 2089183) (lf 2089183))) (node (node (lf 5972893717) (lf 139654889267324) (lf 5972893717) (lf 5972893717)) (node (lf 46734412161093) (lf 837768491972378676) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556703776) (lf 124805575999524) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309863) (lf 7674728321559367811092) (lf 3309863) (lf 3309863))) (node (node (lf 53328528793625) (lf 139650459451420) (lf 53328528793625) (lf 53328528793625)) (node (lf 12249124497688531386380) (lf 7822338323837052616762) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811083) (lf 120960775381080) (lf 811083) (lf 811083)) (node (lf 3490133) (lf 8560262110191096102934) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 122056125841434) (lf 548883)) (node (lf 55528894341157) (lf 1135023662652096540) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854107422429315212) (lf 1144031965579231290) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892973) (lf 666609714691473420) (lf 892973) (lf 892973))) (node (node (lf 9597722763) (lf 17045880839) (lf 1044942872669356064) (lf 9597722763)) (node (lf 1062944631225090188) (lf 7822338308443889827870) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704470204565) (lf 9298140915524447191126) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 675618013189423118) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403111059) (lf 123154362794062) (lf 14764441656) (lf 10403111059)) (node (lf 33539064422427) (lf 139649520271404) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696388194831515674) (lf 1022401787874983958) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293449) (lf 6051225691885624573972) (lf 3293449) (lf 3293449))) (node (node (lf 120407194820747) (lf 94564711235612) (lf 120407194820747) (lf 120407194820747)) (node (lf 127008023044291) (lf 1144037462734798900) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 16844816432) (lf 1859779) (lf 1859779)) (node (lf 3473719) (lf 990876590483390486) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3391851) (lf 990906277566218266) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 139653009899548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436448785) (lf 963882476215320652) (lf 5436448785) (lf 5436448785)) (node (lf 7449731119) (lf 693631312455745548) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136398098436) (lf 139648581017630) (lf 90163980402724) (lf 81000834017453136398098436)) (node (lf 3288719405) (lf 1144031963700183070) (lf 3288719405) (lf 3288719405)) (node (lf 119311441748167) (lf 1135033558256894052) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986683961) (lf 78068547059726) (lf 7986683961) (lf 7986683961))) (node (node (lf 117110136316053) (lf 1035945571099918422) (lf 14899970108) (lf 117110136316053)) (node (lf 68723570810925) (lf 9297996778346138517550) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766861) (lf 124804904910874) (lf 139103053766861) (lf 139103053766861)) (node (lf 3277077) (lf 120956211429396) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 98959670804508) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047159881) (lf 1008918473160097846) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 127558583386168) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3252619) (lf 882796790993436704) (lf 1237127)) (node (lf 7046832169) (lf 783713201815928862) (lf 7046832169) (lf 7046832169)) (node (lf 6107586627) (lf 1144040762880344140) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 7231862344203410636812) (lf 974947) (lf 974947))) (node (node (lf 96217938911371) (lf 98964972617780) (lf 936839987327336486) (lf 96217938911371)) (node (lf 12550824083) (lf 7527082324569524437036) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 124809334849548) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065756268) (lf 78069352497166) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 711652314142883974) (lf 138547391594596) (lf 122060556255302) (lf 711652314142883974)) (node (lf 5570601027) (lf 9298167915131978907694) (lf 5570601027) (lf 5570601027)) (node (lf 140202699612319) (lf 15234203680) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440927) (lf 972858889278521364) (lf 3440927) (lf 3440927))) (node (node (lf 10671579287) (lf 123151745204252) (lf 10671579287) (lf 10671579287)) (node (lf 6107553867) (lf 119853479051318) (lf 6107553867) (lf 6107553867)) (node (lf 860201) (lf 1022435875957178438) (lf 860201) (lf 860201)) (node (lf 3359055) (lf 936831191234347030) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1187973) (lf 3383707) (lf 118753161838624) (lf 1187973)) (node (lf 12550758563) (lf 981871586225602590) (lf 12550758563) (lf 12550758563)) (node (lf 12544182333624451366932) (lf 17046470734) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056403) (lf 990906276626694156) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 17046093831) (lf 108856349261872) (lf 5436219409)) (node (lf 1098977826827436180) (lf 9297996777246626889772) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509781) (lf 124809469083662) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072801) (lf 999907978457432078) (lf 2072801) (lf 2072801))) (node (node (lf 10268893333) (lf 86866653331484) (lf 10268893333) (lf 10268893333)) (node (lf 97926681079912863791333380) (lf 9297996781644673400884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212113) (lf 1022425978070679588) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457325) (lf 999907978860085268) (lf 3457325) (lf 3457325))) (node (node (lf 87046200935750735069642768) (lf 1008918473160097820) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 121509793849541) (lf 8486421110491804434490) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958125) (lf 122060287205464) (lf 1958125) (lf 1958125)) (node (lf 3473751) (lf 747682203089240090) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 936833390257373210) (lf 155653)) (node (lf 2617548835) (lf 116553870327836) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 981886979388588090) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 5460875833932270125068) (lf 1958091) (lf 1958091))) (node (node (lf 1384593) (lf 9060139036) (lf 108856349261856) (lf 1384593)) (node (lf 26941055082509) (lf 139648580370462) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 9298140914424935563348) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056518695862450) (lf 666610813934665742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 1008908580172857402) (lf 127550328635440) (lf 1204243)) (node (lf 31339772698647) (lf 981879282807193644) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622493385) (lf 1022408384810631188) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260675) (lf 999917874062229518) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 1134993975837704220) (lf 32437673631771) (lf 32437673631771)) (node (lf 918844288368394372) (lf 1008905279020580916) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961617) (lf 124805710217254) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178801) (lf 999917874464882708) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335429) (lf 3391845) (lf 972862187813437466) (lf 1335429)) (node (lf 6641602578041397330052) (lf 1035945568885194780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100949364581849158054887438) (lf 1008908577824047162) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389500973) (lf 8559955859918876213260) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476787339) (lf 86870478733342) (lf 972891874627551264) (lf 11476787339)) (node (lf 26941189349415) (lf 1144026466141962270) (lf 26941189349415) (lf 26941189349415)) (node (lf 9003002017000365523092) (lf 1144052858179518550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 999881590177972238) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 17046290439) (lf 127558247841848) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 1144013273075974190) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 124804636573718) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 990876590349172756) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 837765192095219740) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1035945575395639430) (lf 1144040761269731380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 107598678076771388835266596) (lf 124809065988144) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 82467130441750) (lf 3359035) (lf 3359035)))) (node (node (node (lf 565253) (lf 3375473) (lf 122060555894810) (lf 565253)) (node (lf 1035923583082487942) (lf 139653412601884) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1008921229187940496) (lf 9298113888429124780108) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7315726417) (lf 738667307118886924) (lf 7315726417) (lf 7315726417))) (node (node (lf 918813498284261508) (lf 1135001673023848492) (lf 1044925280483213348) (lf 918813498284261508)) (node (lf 3691421747) (lf 9298167906335885885470) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 1022398488668962828) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862694456) (lf 120955808776206) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1237015) (lf 139652607197191) (lf 8560181070686570725444) (lf 1237015)) (node (lf 1532079) (lf 1144026467215704110) (lf 1532079) (lf 1532079)) (node (lf 1135030266232520916) (lf 1022431474957811738) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3227927) (lf 7674584206371291693076) (lf 3227927) (lf 3227927))) (node (node (lf 10478020867438799962132) (lf 963869282075574300) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14027399365) (lf 123151745400886) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 15235514428) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 82467130572822) (lf 3293509) (lf 3293509)))) (node (node (node (lf 204807) (lf 3473785) (lf 1044926379994693664) (lf 204807)) (node (lf 1400875) (lf 8486285987109820284958) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 1135023662652096590) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 936825693676109836) (lf 679987) (lf 679987))) (node (node (lf 783713206178758790) (lf 1135006071070359604) (lf 120957419618342) (lf 783713206178758790)) (node (lf 33538930286613) (lf 94563234922540) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401685) (lf 124804099473422) (lf 5973401685) (lf 5973401685)) (node (lf 16980549853) (lf 120955808972814) (lf 16980549853) (lf 16980549853))) (node (node (lf 1253401) (lf 1135033558256893957) (lf 122060556337232) (lf 1253401)) (node (lf 14161600707) (lf 9298194936729743179822) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621479582) (lf 124809065988128) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277089) (lf 891794094777925652) (lf 3277089) (lf 3277089))) (node (node (lf 10671546511) (lf 954865381221548060) (lf 10671546511) (lf 10671546511)) (node (lf 13758980235) (lf 139653009899574) (lf 13758980235) (lf 13758980235)) (node (lf 128108541313192) (lf 1022435876628267088) (lf 128108541313192) (lf 128108541313192)) (node (lf 3260753) (lf 990900779739562006) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155655) (lf 3440987) (lf 1044919782924877850) (lf 155655)) (node (lf 11476967587) (lf 6711525404) (lf 11476967587) (lf 11476967587)) (node (lf 121509793800333) (lf 139650459615290) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056363) (lf 7674485122781442850828) (lf 2056363) (lf 2056363))) (node (node (lf 1646761) (lf 117656804573212) (lf 14898659360) (lf 1646761)) (node (lf 90673421184014633310388236) (lf 8043618172535514284062) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 134705007239381) (lf 9298167936022699835476) (lf 134705007239381) (lf 134705007239381)) (node (lf 958549) (lf 7969660050658608447502) (lf 958549) (lf 958549))) (node (node (lf 5570207763) (lf 139650460082234) (lf 120960238354480) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 8265096202707324796972) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 977398781112287384) (lf 1022424877485293588) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3514795) (lf 675621310113693716) (lf 3514795) (lf 3514795))) (node (node (lf 50029859659795) (lf 94561624227868) (lf 50029859659795) (lf 50029859659795)) (node (lf 1630279) (lf 8265096207105371308084) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764496) (lf 1022425978204897318) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309873) (lf 693636808134836246) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 3539301) (lf 7674728324857902694426) (lf 1335431)) (node (lf 810742502202318980) (lf 119853479051292) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1712209) (lf 1035930175722520634) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 675616913946230796) (lf 15906480301) (lf 15906480301))) (node (node (lf 7453250302387237781643) (lf 954849991481524254) (lf 120960775290912) (lf 7453250302387237781643)) (node (lf 11142328842871013457934) (lf 1134993975838097438) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 48934106488855) (lf 1144040763819868250) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 693632411967373326) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 139652204494853) (lf 122059078811708) (lf 46732801187861)) (node (lf 33539064504365) (lf 7527109347266800336942) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224362949183415074970) (lf 124809334931478) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 81367081943060) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 963865983540641820) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5973286983) (lf 981886979388424246) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 15234203704) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 972859988789952534) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1613957) (lf 3482023) (lf 90163980304416) (lf 1613957)) (node (lf 3288670247) (lf 6862963501421172195358) (lf 3288670247) (lf 3288670247)) (node (lf 1008921229187940496) (lf 1144034165810479180) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1657385143260479536) (lf 76969840738316) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 25840603766799) (lf 95666571755566) (lf 122056797028388) (lf 25840603766799)) (node (lf 3691405331) (lf 139648580747294) (lf 3691405331) (lf 3691405331)) (node (lf 118211661586583) (lf 1022408384273760268) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007707) (lf 747675607495917582) (lf 1007707) (lf 1007707))) (node (node (lf 84023517438318590189256710) (lf 1035951068658057312) (lf 122060556238916) (lf 84023517438318590189256710)) (node (lf 2089135) (lf 139649654308910) (lf 2089135) (lf 2089135)) (node (lf 123710025195735) (lf 138003474497562) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277083) (lf 7674593213570546450452) (lf 3277083) (lf 3277083))) (node (node (lf 18144022454287) (lf 1035926877187244060) (lf 18144022454287) (lf 18144022454287)) (node (lf 15638077641) (lf 1008922871206674486) (lf 15638077641) (lf 15638077641)) (node (lf 860263) (lf 1022425980218163268) (lf 860263) (lf 860263)) (node (lf 3260743) (lf 120956345778198) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598041) (lf 3375485) (lf 114354578391072) (lf 598041)) (node (lf 3959808043) (lf 6862999530218191224862) (lf 3959808043) (lf 3959808043)) (node (lf 14430134419) (lf 1035945568885194830) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 120955674755084) (lf 2007251) (lf 2007251))) (node (node (lf 3288473615) (lf 112159112134710) (lf 122060555993126) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 1135001672419295276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 124804099702798) (lf 6510288981) (lf 6510288981)) (node (lf 2089207) (lf 972855590743670798) (lf 2089207) (lf 2089207))) (node (node (lf 5972893719) (lf 139654889177093) (lf 1044956074325377112) (lf 5972893719)) (node (lf 46734412128323) (lf 1008905279020384308) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332287299617) (lf 15235530784) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 122055723286548) (lf 3162407) (lf 3162407))) (node (node (lf 999886538786652302) (lf 102261292744732) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535388921869) (lf 139653412601910) (lf 44535388921869) (lf 44535388921869)) (node (lf 892971) (lf 122059750137936) (lf 892971) (lf 892971)) (node (lf 3391829) (lf 999913476552523798) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 8560036932408750424090) (lf 286731)) (node (lf 12013887651) (lf 963886874261880860) (lf 12013887651) (lf 12013887651)) (node (lf 8117504253868195217548) (lf 9298113878533520130106) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893029) (lf 6051198665889813790732) (lf 893029) (lf 893029))) (node (node (lf 1812045835) (lf 126452897726492) (lf 972885277557686304) (lf 1812045835)) (node (lf 130303739076749) (lf 9297996769550045495326) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771093) (lf 139652204626004) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566517) (lf 675618011578810382) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 139651667558407) (lf 127558113624112) (lf 10403094675)) (node (lf 3825655833) (lf 9298167914032467279916) (lf 3825655833) (lf 3825655833)) (node (lf 1558312547387064394) (lf 122055723606036) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3211529) (lf 990874391325884436) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776339) (lf 963864884028997660) (lf 102815008776339) (lf 102815008776339)) (node (lf 98531217785703672605851654) (lf 8265123228703135580212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811075) (lf 1044959919260631078) (lf 811075) (lf 811075)) (node (lf 3473717) (lf 693636810013884438) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3457383) (lf 999907979262738458) (lf 1597579)) (node (lf 56628540203047) (lf 123152013983772) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223439) (lf 1144040761672384570) (lf 6510223439) (lf 6510223439)) (node (lf 909359) (lf 693631310576697356) (lf 909359) (lf 909359))) (node (node (lf 42334217805837) (lf 1035914784774340638) (lf 127558113624096) (lf 42334217805837)) (node (lf 131403384938639) (lf 1144030864188538910) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511405016791359471638) (lf 139653009932384) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 999883789201260558) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980840616371656237060) (lf 1008923973335646294) (lf 1044949469739221052) (lf 83418980840616371656237060)) (node (lf 68723570860077) (lf 8043618181331607306286) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 124804904779802) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178773) (lf 891794094777696276) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 1035923578652311580) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047028805) (lf 112155421147190) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288167) (lf 124809065988152) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277117) (lf 990882088041611286) (lf 3277117) (lf 3277117)))) (node (node (node (lf 319495) (lf 3391859) (lf 91262686642208) (lf 319495)) (node (lf 3825541157) (lf 1144008873955655710) (lf 3825541157) (lf 3825541157)) (node (lf 5704933443) (lf 1035940071327170636) (lf 5704933443) (lf 5704933443)) (node (lf 958563) (lf 120955674558476) (lf 958563) (lf 958563))) (node (node (lf 81604190059559036492267526) (lf 1135002772535476270) (lf 91263223595046) (lf 81604190059559036492267526)) (node (lf 12148170915) (lf 7895990184446622285868) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 1022424876948422668) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 999890386271125518) (lf 2056411) (lf 2056411))) (node (node (lf 118207768879251) (lf 126450683117573) (lf 990910678565584966) (lf 118207768879251)) (node (lf 17114194079) (lf 1144030865262280750) (lf 17114194079) (lf 17114194079)) (node (lf 123710025162911) (lf 124805710135328) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522845) (lf 122055723188244) (lf 3522845) (lf 3522845))) (node (node (lf 1288047087694594062) (lf 112155286749212) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 5302231115) (lf 117654455762998) (lf 5302231115) (lf 5302231115)) (node (lf 7047258185) (lf 124809469526084) (lf 7047258185) (lf 7047258185)) (node (lf 3440973) (lf 120956345843734) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1253511) (lf 3473789) (lf 127550328537120) (lf 1253511)) (node (lf 11611234467) (lf 918821190502891550) (lf 11611234467) (lf 11611234467)) (node (lf 48933972369477) (lf 1135030259721961550) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 120955674787852) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 138547391594550) (lf 14764408880) (lf 5435957261)) (node (lf 99517749035156) (lf 8264979109117012951084) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510288969) (lf 1022435872199081998) (lf 6510288969) (lf 6510288969)) (node (lf 17114783967) (lf 999906878945787918) (lf 17114783967) (lf 17114783967))) (node (node (lf 3825475609) (lf 783713199668314140) (lf 3825475609) (lf 3825475609)) (node (lf 55531042054213) (lf 7896044232040197341236) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401054597152) (lf 124805576065060) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3375405) (lf 7969876226739257507860) (lf 3375405) (lf 3375405))) (node (node (lf 53328528793617) (lf 112155421147164) (lf 53328528793617) (lf 53328528793617)) (node (lf 12249124496039062568972) (lf 7896125300132025040954) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 124809335472216) (lf 811051) (lf 811051)) (node (lf 3359063) (lf 122060555862038) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3473761) (lf 84666422329370) (lf 548899)) (node (lf 88253503491431971867082756) (lf 139652204494876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898083468) (lf 8265123232001670463546) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 7231790286609372577804) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 17046757404) (lf 936857579513495584) (lf 10403029131)) (node (lf 129753983303820) (lf 7896125284738862252062) (lf 129753983303820) (lf 129753983303820)) (node (lf 9003002018649834406084) (lf 1144034166481567830) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549845) (lf 675618013457858574) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013723795) (lf 8926298190) (lf 14898659384) (lf 12013723795)) (node (lf 11585104750433446281258) (lf 1144040760732860460) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 122610379350171) (lf 124804636344342) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 693635709696950292) (lf 3326217) (lf 3326217))) (node (node (lf 120409073901723) (lf 1135001672419213340) (lf 120409073901723) (lf 120409073901723)) (node (lf 963880284776317062) (lf 1035926877187637300) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859747) (lf 124807723647024) (lf 1859747) (lf 1859747)) (node (lf 3522871) (lf 999883789738131478) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 999913476820959258) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 126450683117596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6510223377) (lf 112156897558604) (lf 6510223377) (lf 6510223377)) (node (lf 17114718439) (lf 7674539165976971395084) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743115) (lf 139648580173831) (lf 972867685371478052) (lf 95117487743115)) (node (lf 3288719401) (lf 8265123216608507674654) (lf 3288719401) (lf 3288719401)) (node (lf 119311441748119) (lf 139653412601956) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852466233) (lf 78069083930638) (lf 7852466233) (lf 7852466233))) (node (node (lf 810731505810817156) (lf 1135024762902249558) (lf 127558113624124) (lf 810731505810817156)) (node (lf 68723570810909) (lf 1144016571610906670) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890928845) (lf 124804904976410) (lf 123709890928845) (lf 123709890928845)) (node (lf 3293461) (lf 122055723057172) (lf 3293461) (lf 3293461))) (node (node (lf 33537319477269) (lf 837768490630152220) (lf 33537319477269) (lf 33537319477269)) (node (lf 13490512069) (lf 112156897542198) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 124807723647036) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178821) (lf 7674593214670058078230) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3375481) (lf 936839987327189024) (lf 1368199)) (node (lf 7046897705) (lf 7895990176750040891422) (lf 7046897705) (lf 7046897705)) (node (lf 6107586579) (lf 1144052857508429900) (lf 6107586579) (lf 6107586579)) (node (lf 974931) (lf 7674584201973245181964) (lf 974931) (lf 974931))) (node (node (lf 6420178585566483398790) (lf 963869285229969460) (lf 120957419585574) (lf 6420178585566483398790)) (node (lf 837768498751226002) (lf 8264952087519248678956) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002144061472918) (lf 124809469067276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020088513050675347516) (lf 936826793187737614) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7895918115861830975622) (lf 17046470661) (lf 1044957172629045318) (lf 7895918115861830975622)) (node (lf 13356277955) (lf 1144037462332145710) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579551) (lf 124807723647008) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522847) (lf 120956211626004) (lf 3522847) (lf 3522847))) (node (node (lf 122606218076311) (lf 138546787041308) (lf 122606218076311) (lf 122606218076311)) (node (lf 5302214667) (lf 1135026961187029046) (lf 5302214667) (lf 5302214667)) (node (lf 15638249672) (lf 124809335324742) (lf 15638249672) (lf 15638249672)) (node (lf 3408207) (lf 972859988790181910) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1253509) (lf 86870478536709) (lf 14764408864) (lf 1253509)) (node (lf 12550758539) (lf 1008893184392478750) (lf 12550758539) (lf 12550758539)) (node (lf 12544308436063486623764) (lf 139654889177166) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056371) (lf 8560226075896518934540) (lf 2056371) (lf 2056371))) (node (node (lf 9731956877) (lf 17046757430) (lf 114354578489392) (lf 9731956877)) (node (lf 1098977826827436180) (lf 1144016571476688940) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441764553) (lf 1044959917650018318) (lf 119311441764553) (lf 119311441764553)) (node (lf 17047716064) (lf 7969930266636251168782) (lf 17047716064) (lf 17047716064))) (node (node (lf 14563877015) (lf 963857187447488540) (lf 14563877015) (lf 14563877015)) (node (lf 97926681115941660810297348) (lf 1144016572013559860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321437) (lf 1022431475628900388) (lf 15101321437) (lf 15101321437)) (node (lf 3522861) (lf 990906277163565076) (lf 3522861) (lf 3522861))) (node (node (lf 10625756950164884652056) (lf 112156897542172) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 112713566560397) (lf 9298077849736501100602) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941731) (lf 1044959922616074328) (lf 1941731) (lf 1941731)) (node (lf 3490135) (lf 84665616826394) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 972862187813208090) (lf 286725)) (node (lf 2885984291) (lf 117653516173340) (lf 2885984291) (lf 2885984291)) (node (lf 130306960662733) (lf 1008908577555464250) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 639588115048153100) (lf 1958059) (lf 1958059))) (node (node (lf 1646737) (lf 102258473926663) (lf 114354578489376) (lf 1646737)) (node (lf 33538393350157) (lf 7527109338470707314718) (lf 33538393350157) (lf 33538393350157)) (node (lf 119311307530389) (lf 1144034166347350100) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 666610814203101198) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 139650459451397) (lf 891820483057057840) (lf 1543675923)) (node (lf 30239992635415) (lf 1008900880974069804) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008925627905638600) (lf 124804502257684) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3293443) (lf 122060555796494) (lf 3293443) (lf 3293443))) (node (node (lf 50029859676187) (lf 139648580173852) (lf 50029859676187) (lf 50029859676187)) (node (lf 954873085387358340) (lf 1135006070466002996) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15101305049) (lf 124805710282790) (lf 15101305049) (lf 15101305049)) (node (lf 3211569) (lf 122060555845652) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597573) (lf 3424613) (lf 120956614311962) (lf 1597573)) (node (lf 774711505958748292) (lf 1135024762163740700) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12322920481182758551566) (lf 8486511182484352008250) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315497005) (lf 5682272791614206427148) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624270987) (lf 837756401169678366) (lf 120960238354464) (lf 13624270987)) (node (lf 26941189349391) (lf 963857187447881758) (lf 26941189349391) (lf 26941189349391)) (node (lf 9003002018649834291348) (lf 1144037465284935770) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974951) (lf 6125012664882062114830) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 17046757454) (lf 936856480001851452) (lf 1220629)) (node (lf 12550824091) (lf 1008901980485500974) (lf 12550824091) (lf 12550824091)) (node (lf 9224371956933029675210) (lf 1022424877619511318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 999883789603913748) (lf 3293453) (lf 3293453))) (node (node (lf 981886983952621714) (lf 918829986595848220) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1646665) (lf 1144052855897817140) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 15235514416) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 82467398877206) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155205) (lf 3408241) (lf 1044957169676255258) (lf 1155205)) (node (lf 1035923583015338118) (lf 139654889177116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912656949392) (lf 1144030867275546700) (lf 114912656949392) (lf 114912656949392)) (node (lf 7315529777) (lf 747674506507845644) (lf 7315529777) (lf 7315529777))) (node (node (lf 918828891447050372) (lf 139649520541740) (lf 936838887815741476) (lf 918828891447050372)) (node (lf 3959857203) (lf 1144037461258403870) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1022401787203895308) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338057388088) (lf 122055320403982) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 30238650327059) (lf 139652607565914) (lf 999913479639531588) (lf 30238650327059)) (node (lf 1532063) (lf 954858784151945262) (lf 1532063) (lf 1532063)) (node (lf 1135030266232520908) (lf 1022435873004388378) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3277079) (lf 990882087907393556) (lf 3277079) (lf 3277079))) (node (node (lf 10478020865789331144716) (lf 981883680853491740) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14564270277) (lf 6711525430) (lf 14564270277) (lf 14564270277)) (node (lf 7047274597) (lf 16846127164) (lf 7047274597) (lf 7047274597)) (node (lf 3342661) (lf 82467399008278) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335889) (lf 3506553) (lf 3758489632) (lf 335889)) (node (lf 3154485291) (lf 9297942726354516951070) (lf 3154485291) (lf 3154485291)) (node (lf 14295916691) (lf 139652204494926) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 972854491231944716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 139650056749061) (lf 122056931246118) (lf 1187857)) (node (lf 31339638464533) (lf 954857684640120876) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288983) (lf 1022407284896333838) (lf 6510288983) (lf 6510288983)) (node (lf 16980484317) (lf 122055320600590) (lf 16980484317) (lf 16980484317))) (node (node (lf 1677910037) (lf 139653412601861) (lf 1044956073788506192) (lf 1677910037)) (node (lf 14161633475) (lf 1144040760867078190) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621446814) (lf 14764761120) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3178789) (lf 936830091722719252) (lf 3178789) (lf 3178789))) (node (node (lf 122606218043535) (lf 963872580610506780) (lf 122606218043535) (lf 122606218043535)) (node (lf 14698504387) (lf 126450683117622) (lf 14698504387) (lf 14698504387)) (node (lf 15638003880) (lf 120960238510160) (lf 15638003880) (lf 15638003880)) (node (lf 3342673) (lf 999907978994302998) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286727) (lf 3473755) (lf 747682204297248794) (lf 286727)) (node (lf 12013838499) (lf 126450682937372) (lf 12013838499) (lf 12013838499)) (node (lf 130305886822541) (lf 8265096210403906191418) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 990869992742436876) (lf 1663147) (lf 1663147))) (node (node (lf 7379454317793767374980) (lf 123151744991239) (lf 127550328635424) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 8264979101420431556638) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510599237781) (lf 1144037464882282580) (lf 121510599237781) (lf 121510599237781)) (node (lf 958517) (lf 990873291411587086) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 1008918475643289676) (lf 122059749982256) (lf 1812127763)) (node (lf 31339772813337) (lf 1144030865128063020) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905540248) (lf 1022431474555158548) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3547567) (lf 675621311724306452) (lf 3547567) (lf 3547567))) (node (node (lf 50029859659787) (lf 837764092583575580) (lf 50029859659787) (lf 50029859659787)) (node (lf 47834058006599) (lf 1144030865664933940) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859683) (lf 936839988602601510) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 6125012669280108625942) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3359079) (lf 7969876230037792391194) (lf 1597575)) (node (lf 1368103) (lf 1035947767908483100) (lf 1368103) (lf 1368103)) (node (lf 53331750412365) (lf 1135009369001066554) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 7674521151578461880332) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 963857190736281630) (lf 122060286918688) (lf 1155085)) (node (lf 11142328842320922066958) (lf 139648580567070) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 47834326425623) (lf 1144052858447954010) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 7305604285601620901902) (lf 7986798647) (lf 7986798647))) (node (node (lf 83417800140907063963435012) (lf 139652204896340) (lf 972891874627551292) (lf 83417800140907063963435012)) (node (lf 33539064504349) (lf 837765193437495342) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956382669815962) (lf 138003474464790) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 81367618813972) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 981880382318559260) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047028807) (lf 1008908577555300406) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563297027211302) (lf 124807723647032) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 120956345647126) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3506545) (lf 936838887815544864) (lf 1105927)) (node (lf 3825541159) (lf 7895981169550786134046) (lf 3825541159) (lf 3825541159)) (node (lf 1728595) (lf 1008918473428697164) (lf 1728595) (lf 1728595)) (node (lf 1657385143260282928) (lf 891789696731185164) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 43432789811215) (lf 95666437734446) (lf 1044925280483246116) (lf 43432789811215)) (node (lf 3959840803) (lf 1144040759793336350) (lf 3959840803) (lf 3959840803)) (node (lf 135804653068487) (lf 124803965386764) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007675) (lf 7305658328797149446158) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546404981246148614) (lf 1135030260326170720) (lf 990906280519008326) (lf 84023517546404981246148614)) (node (lf 2089119) (lf 8265096203806836424750) (lf 2089119) (lf 2089119)) (node (lf 140202833862875) (lf 138003608715290) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375389) (lf 990883187419037716) (lf 3375389) (lf 3375389))) (node (node (lf 18144022421519) (lf 1135006070465789980) (lf 18144022421519) (lf 18144022421519)) (node (lf 15638143177) (lf 116554944118838) (lf 15638143177) (lf 15638143177)) (node (lf 7047274537) (lf 1022431477776384068) (lf 7047274537) (lf 7047274537)) (node (lf 3342663) (lf 122055857405974) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598057) (lf 3391869) (lf 118753161773088) (lf 598057)) (node (lf 3959775267) (lf 9297969747952281223198) (lf 3959775267) (lf 3959775267)) (node (lf 14698569923) (lf 1135024762163740750) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 882782497342455820) (lf 2007219) (lf 2007219))) (node (node (lf 5435957263) (lf 8926117942) (lf 1044956070969933862) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 139649519894572) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287332377) (lf 1022424877082640398) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114718431) (lf 120955809005582) (lf 17114718431) (lf 17114718431))) (node (node (lf 2214797333) (lf 139654889250940) (lf 127558248792168) (lf 2214797333)) (node (lf 55530505150531) (lf 1135006070465806388) (lf 55530505150531) (lf 55530505150531)) (node (lf 193520556769360) (lf 127558583386144) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227943) (lf 1044916484390223892) (lf 3227943) (lf 3227943))) (node (node (lf 18144022470681) (lf 1035930175722176540) (lf 18144022470681) (lf 18144022470681)) (node (lf 44535388872717) (lf 139654889177142) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 124809469624400) (lf 909387) (lf 909387)) (node (lf 3424597) (lf 990910675344359446) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3375457) (lf 84666422263834) (lf 548875)) (node (lf 1351717) (lf 1008922871206674460) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 1144030866067587130) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1024109) (lf 666609713886167052) (lf 1024109) (lf 1024109))) (node (node (lf 1812062219) (lf 138547525812252) (lf 120959432949792) (lf 1812062219)) (node (lf 95119165653132) (lf 1144016570537164830) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510330671253) (lf 1144040763417215060) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852564565) (lf 6124994650483552600078) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013707411) (lf 117656804573262) (lf 114354578489400) (lf 12013707411)) (node (lf 11511025036863824265240) (lf 1144037462197927980) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1558312547387064346) (lf 124809469132820) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3227913) (lf 999881590580625428) (lf 3227913) (lf 3227913))) (node (node (lf 120407194820755) (lf 981879282806915100) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217821732469624815622) (lf 1144034164199866420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811043) (lf 15234170928) (lf 811043) (lf 811043)) (node (lf 3522869) (lf 7305604289999667413014) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3539303) (lf 8560181047596826542106) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1035951066443415580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465169) (lf 1144052856300470330) (lf 5436465169) (lf 5436465169)) (node (lf 7449927759) (lf 693631311650439180) (lf 7449927759) (lf 7449927759))) (node (node (lf 80999653353768227677749252) (lf 1134993976576671774) (lf 127558247841824) (lf 80999653353768227677749252)) (node (lf 16040452239) (lf 8043744273325080887326) (lf 16040452239) (lf 16040452239)) (node (lf 12618104419007622332438) (lf 1144040764222521440) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781975) (lf 8559982882616152113166) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516071190675) (lf 117654455762951) (lf 120960775290940) (lf 99516071190675)) (node (lf 68723570860061) (lf 8264979110216524578862) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455565) (lf 1022407285701640218) (lf 121510733455565) (lf 121510733455565)) (node (lf 3195157) (lf 936830091722489876) (lf 3195157) (lf 3195157))) (node (node (lf 33537051025429) (lf 1135002771930857500) (lf 33537051025429) (lf 33537051025429)) (node (lf 5973352521) (lf 954875276826345526) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 15235514424) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309885) (lf 747680004737122326) (lf 3309885) (lf 3309885)))) (node (node (node (lf 581639) (lf 3424627) (lf 91263223513120) (lf 581639)) (node (lf 7046766629) (lf 6641611579735509680158) (lf 7046766629) (lf 7046766629)) (node (lf 5704933395) (lf 1135019264605716556) (lf 5704933395) (lf 5704933395)) (node (lf 958547) (lf 122055186186252) (lf 958547) (lf 958547))) (node (node (lf 81605370651179753903570950) (lf 139649654759470) (lf 91263492030502) (lf 81605370651179753903570950)) (node (lf 12148170899) (lf 1144009974406823980) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 1022425976460066828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 8560036925811680657422) (lf 2056379) (lf 2056379))) (node (node (lf 118208171548823) (lf 126452763508836) (lf 999917877820325958) (lf 118208171548823)) (node (lf 139650460401822) (lf 9298122879135705120814) (lf 139650460401822) (lf 139650460401822)) (node (lf 140202699612375) (lf 15234105376) (lf 140202699612375) (lf 140202699612375)) (node (lf 3359007) (lf 81367887446036) (lf 3359007) (lf 3359007))) (node (node (lf 1288047087694561294) (lf 5234933788) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 6107537483) (lf 1035945568885194806) (lf 6107537483) (lf 6107537483)) (node (lf 7047258153) (lf 1044959921273897028) (lf 7047258153) (lf 7047258153)) (node (lf 3457357) (lf 122055857471510) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384583) (lf 3506557) (lf 4026990624) (lf 1384583)) (node (lf 12550774955) (lf 86866653528094) (lf 12550774955) (lf 12550774955)) (node (lf 48933972254741) (lf 139653009899598) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 122055186415628) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 138546787041287) (lf 127550328602672) (lf 3288604689)) (node (lf 134152566751396) (lf 837764095402262572) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288921) (lf 124809334865934) (lf 6510288921) (lf 6510288921)) (node (lf 2089213) (lf 7969885230639977381902) (lf 2089213) (lf 2089213))) (node (node (lf 5972959257) (lf 837756396002066460) (lf 5972959257) (lf 5972959257)) (node (lf 55531042086981) (lf 8043618184630142189620) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401054597152) (lf 124805576097828) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391789) (lf 7674737328758622568468) (lf 3391789) (lf 3391789))) (node (node (lf 53328528777233) (lf 954875276826345500) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912724082885) (lf 8043699252721969889338) (lf 114912724082885) (lf 114912724082885)) (node (lf 614443) (lf 122060287008856) (lf 614443) (lf 614443)) (node (lf 3408215) (lf 1044956069896192022) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 936833390257569818) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 981902372551442460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535523139599) (lf 8486484160886587736122) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315693645) (lf 7674512144379207122956) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476770955) (lf 774706006386376734) (lf 120959567183904) (lf 11476770955)) (node (lf 1062944631225090188) (lf 8265060166213724373022) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117540287063797563540) (lf 1144037465016500310) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549813) (lf 7305586271203111387150) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 126452897726542) (lf 127550328635448) (lf 14161207443)) (node (lf 11585104750433446281242) (lf 1144052855360946220) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 121510733439131) (lf 1022408384944848918) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 693635710233821204) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 139649519812636) (lf 120409073868947) (lf 120409073868947)) (node (lf 1035937878814244998) (lf 1135006070466183220) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731139018789) (lf 114355853721648) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227961) (lf 738672804677025814) (lf 3227961) (lf 3227961)))) (node (node (node (lf 106501) (lf 3457387) (lf 8560226083593100328986) (lf 106501)) (node (lf 783718705347707014) (lf 138546787418140) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 101553310987325458780586000) (lf 1135019264605536332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 7969687071156861091852) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835723) (lf 139648581034014) (lf 1044925280483147812) (lf 112711552835723)) (node (lf 3288719377) (lf 9298140884738121613342) (lf 3288719377) (lf 3288719377)) (node (lf 122610110881991) (lf 139654889177188) (lf 122610110881991) (lf 122610110881991)) (node (lf 7047159865) (lf 78069352366094) (lf 7047159865) (lf 7047159865))) (node (node (lf 954846693886673028) (lf 139652338728967) (lf 127558247841852) (lf 954846693886673028)) (node (lf 68723570745373) (lf 918829986730311726) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218701) (lf 124804905009178) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326229) (lf 1044916484389994516) (lf 3326229) (lf 3326229))) (node (node (lf 33537319477261) (lf 918833285130780700) (lf 33537319477261) (lf 33537319477261)) (node (lf 14027399367) (lf 1135019264605519926) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 124807857881148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195205) (lf 7969741119849947774998) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3408249) (lf 972868784883023904) (lf 1630343)) (node (lf 11342766245) (lf 8043564129339985739806) (lf 11342766245) (lf 11342766245)) (node (lf 102157552558725185994768402) (lf 963886874261880910) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974899) (lf 7969732107153134878732) (lf 974899) (lf 974899))) (node (node (lf 711647915559436422) (lf 981883683739484212) (lf 1044926379994841126) (lf 711647915559436422)) (node (lf 1482805) (lf 9297969755648862617644) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1044959917515800588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065756220) (lf 120955808907278) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 963853893275631750) (lf 17046741092) (lf 990910679236673616) (lf 963853893275631750)) (node (lf 13624713411) (lf 1035923578652753966) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621479638) (lf 124807857881120) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3178785) (lf 122055723253780) (lf 3178785) (lf 3178785))) (node (node (lf 10671579279) (lf 17046093852) (lf 10671579279) (lf 10671579279)) (node (lf 6107521091) (lf 139652607197238) (lf 6107521091) (lf 6107521091)) (node (lf 15638249640) (lf 124809469542470) (lf 15638249640) (lf 15638249640)) (node (lf 3457359) (lf 120956345876502) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384581) (lf 9060139013) (lf 14898626592) (lf 1384581)) (node (lf 1417261) (lf 86868129923102) (lf 1417261) (lf 1417261)) (node (lf 12544308434414017740820) (lf 1144031967324061780) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 122060555780108) (lf 1859795) (lf 1859795))) (node (node (lf 14026940559) (lf 1008908577555300357) (lf 118753161871408) (lf 14026940559)) (node (lf 134152566636692) (lf 9298077842039919706156) (lf 134152566636692) (lf 134152566636692)) (node (lf 119311441764505) (lf 1022401787740766228) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162371) (lf 990906276760911886) (lf 3162371) (lf 3162371))) (node (node (lf 14563877013) (lf 1008893184392282140) (lf 14563877013) (lf 14563877013)) (node (lf 117111747289283) (lf 918833285265195060) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179345) (lf 1022435873675477028) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359023) (lf 999913476418306068) (lf 3359023) (lf 3359023))) (node (node (lf 10625756950164884619280) (lf 1035940071326973980) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 121509793849485) (lf 1144026468021010490) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 15235530972) (lf 1941707) (lf 1941707)) (node (lf 3178841) (lf 84666153697306) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 120956614082586) (lf 548869)) (node (lf 3422855203) (lf 119852807864348) (lf 3422855203) (lf 3422855203)) (node (lf 121510062301325) (lf 1035930175722340410) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 639588116121894924) (lf 1859787) (lf 1859787))) (node (node (lf 1384601) (lf 102263641554972) (lf 118753161871392) (lf 1384601)) (node (lf 33538124849165) (lf 837756397344473118) (lf 33538124849165) (lf 33538124849165)) (node (lf 117112149942421) (lf 1008922871475208276) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024117) (lf 7231790287708884205582) (lf 1024117) (lf 1024117))) (node (node (lf 1812111379) (lf 139650460065850) (lf 1044942872669356080) (lf 1812111379)) (node (lf 11437512781245968695334) (lf 1135001672419491884) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8265118743802991411352) (lf 124804502323220) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3416479) (lf 1044956069359321102) (lf 3416479) (lf 3416479))) (node (node (lf 32437539397643) (lf 783720896249823260) (lf 32437539397643) (lf 32437539397643)) (node (lf 954875284410613892) (lf 139650056962100) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15101305041) (lf 124805710315558) (lf 15101305041) (lf 15101305041)) (node (lf 3244337) (lf 1044956069761974292) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138823) (lf 3457381) (lf 122056125939738) (lf 1138823)) (node (lf 810740302977712260) (lf 139652338728988) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12322920481182758518798) (lf 9298167921729048674362) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16980484301) (lf 675616912067182604) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476885643) (lf 918821194462494750) (lf 122059749982240) (lf 11476885643)) (node (lf 26941189316623) (lf 981871586225799198) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 1035947767908565082) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 693632411162066958) (lf 974935) (lf 974935))) (node (node (lf 46731190509587) (lf 1008922873689800788) (lf 972885277557686332) (lf 46731190509587)) (node (lf 12550758555) (lf 95664222945326) (lf 12550758555) (lf 12550758555)) (node (lf 9224371956933029675162) (lf 1022425977131155478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 8559982885914686996500) (lf 3326221) (lf 3326221))) (node (node (lf 981886983952621706) (lf 95662746484764) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4899528773) (lf 102259816349750) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 127558583386160) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 891795194289324054) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1220741) (lf 3441009) (lf 90163174998048) (lf 1220741)) (node (lf 1384489) (lf 6641602572536254922782) (lf 1384489) (lf 1384489)) (node (lf 123159329734800) (lf 9298122895628379537484) (lf 123159329734800) (lf 123159329734800)) (node (lf 7047094321) (lf 76969035431948) (lf 7047094321) (lf 7047094321))) (node (node (lf 918828891648401540) (lf 139649520558124) (lf 972867685371576356) (lf 918828891648401540)) (node (lf 3959873587) (lf 1035914782559731742) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 124803965255692) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693417238545760312) (lf 1044913185855111182) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 47832447049751) (lf 123154228609120) (lf 8560226106682844512324) (lf 47832447049751)) (node (lf 2089147) (lf 1008901980485697582) (lf 2089147) (lf 2089147)) (node (lf 1135028616763703500) (lf 120956614631450) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3293463) (lf 8560027921910960783380) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 1008905279020367900) (lf 1302559) (lf 1302559)) (node (lf 15638012101) (lf 138546787237942) (lf 15638012101) (lf 15638012101)) (node (lf 7047274597) (lf 15235530812) (lf 7047274597) (lf 7047274597)) (node (lf 3162439) (lf 936831191234248726) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598033) (lf 3187075) (lf 4026925088) (lf 598033)) (node (lf 3959791659) (lf 1144009973467299870) (lf 3959791659) (lf 3959791659)) (node (lf 14698602707) (lf 1008923970718318670) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 120955674689548) (lf 2023669) (lf 2023669))) (node (node (lf 1140973581) (lf 139650057412660) (lf 999913477626265638) (lf 1140973581)) (node (lf 33538661720085) (lf 1008900880973873196) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401673) (lf 1022408384407977998) (lf 5973401673) (lf 5973401673)) (node (lf 1139548161054703836) (lf 1044913185855307790) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214797335) (lf 139653412855910) (lf 1044957173300133968) (lf 2214797335)) (node (lf 8338874188302428700867) (lf 1144052855495163950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915530088606) (lf 15235514400) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3195173) (lf 972858889278554132) (lf 3195173) (lf 3195173))) (node (node (lf 14966579351) (lf 981886979388424220) (lf 14966579351) (lf 14966579351)) (node (lf 14698504331) (lf 138546787418166) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 124809335406672) (lf 893027) (lf 893027)) (node (lf 3277139) (lf 7969930271034297679894) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548871) (lf 3490139) (lf 747682204565684250) (lf 548871)) (node (lf 11476983971) (lf 138546787237916) (lf 11476983971) (lf 11476983971)) (node (lf 130306960629901) (lf 954865382295502906) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 5682263784414951669772) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1138699) (lf 9060515868) (lf 891820483057057824) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 837756398820868126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134704738771141) (lf 1035944469373681748) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566565) (lf 999880490666328078) (lf 8389566565) (lf 8389566565))) (node (node (lf 5570256915) (lf 139651667558405) (lf 1044949469739221040) (lf 5570256915)) (node (lf 3825655861) (lf 9298122878036193493036) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627771322520) (lf 1022435872601735188) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3383707) (lf 675621311992741908) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 94563234840604) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630687948871) (lf 9298122882434240004148) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 1022435873809694758) (lf 827491) (lf 827491)) (node (lf 3391797) (lf 693636809208578070) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3408231) (lf 7674737332057157451802) (lf 1204363)) (node (lf 56628540153895) (lf 1135026961187029020) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465229) (lf 139650459795514) (lf 5436465229) (lf 5436465229)) (node (lf 909415) (lf 990874390789013516) (lf 909415) (lf 909415))) (node (node (lf 42333143932939) (lf 981871589245796382) (lf 1044953867785797664) (lf 42333143932939)) (node (lf 11745452175) (lf 8265096195010743402526) (lf 11745452175) (lf 11745452175)) (node (lf 12618104419557713788998) (lf 1035951066443448416) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986667575) (lf 7674539167076483022862) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 139652204494855) (lf 120960238354492) (lf 83418980732527781374738436)) (node (lf 68723570860085) (lf 7822257252446690033710) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890978005) (lf 124809469149206) (lf 123709890978005) (lf 123709890978005)) (node (lf 3260687) (lf 81367887249428) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 1008901980485435420) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436416069) (lf 1135009369000722486) (lf 5436416069) (lf 5436416069)) (node (lf 135805726957799) (lf 124807857881144) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195197) (lf 122055857274902) (lf 3195197) (lf 3195197)))) (node (node (node (lf 122887) (lf 3539313) (lf 972867685371379744) (lf 122887)) (node (lf 7046766631) (lf 774706004037566494) (lf 7046766631) (lf 7046766631)) (node (lf 5839167571) (lf 9298167931624653324364) (lf 5839167571) (lf 5839167571)) (node (lf 1657384043480219696) (lf 936825693675978764) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 43432789794827) (lf 1008901982968873006) (lf 7674728330355460833316) (lf 43432789794827)) (node (lf 3959840787) (lf 1144052854421422110) (lf 3959840787) (lf 3959840787)) (node (lf 122609976533143) (lf 124803965452300) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 7674593210272011567118) (lf 2072827) (lf 2072827))) (node (node (lf 84023517546408279848181766) (lf 139653010202720) (lf 999913479773749318) (lf 84023517546408279848181766)) (node (lf 17114292399) (lf 954858785225736238) (lf 17114292399) (lf 17114292399)) (node (lf 123710025195679) (lf 1044959918455324698) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391773) (lf 81367887380500) (lf 3391773) (lf 3391773))) (node (node (lf 17044242358287) (lf 139650056749084) (lf 17044242358287) (lf 17044242358287)) (node (lf 8560262142083443769540) (lf 1135023662652096566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274537) (lf 1022435875822960708) (lf 7047274537) (lf 7047274537)) (node (lf 3375437) (lf 936831191234314262) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 14764343328) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 1144013272002232350) (lf 3959775243) (lf 3959775243)) (node (lf 14698569875) (lf 139652338729038) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 936825693676208140) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 9060335670) (lf 4026990640) (lf 2214731789)) (node (lf 99517816152213) (lf 837764093925867564) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 1022425976594284558) (lf 5973385289) (lf 5973385289)) (node (lf 2089199) (lf 122055320633358) (lf 2089199) (lf 2089199))) (node (node (lf 3825410069) (lf 139654889177095) (lf 3825410069) (lf 3825410069)) (node (lf 55531042021443) (lf 139650056765492) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556769312) (lf 1022408385884373028) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260711) (lf 7305793440084505690132) (lf 3260711) (lf 3260711))) (node (node (lf 53328528793629) (lf 1135009369000722460) (lf 53328528793629) (lf 53328528793629)) (node (lf 12249124497688531386436) (lf 918836583800078394) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909355) (lf 1044959922079203408) (lf 909355) (lf 909355)) (node (lf 3473749) (lf 999917874599100438) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 936833390257504282) (lf 286739)) (node (lf 55528357437477) (lf 116554944118812) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854109071898132620) (lf 8265105217603160948794) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893005) (lf 666609714423037964) (lf 893005) (lf 893005))) (node (node (lf 2885902347) (lf 17045880837) (lf 122058944577568) (lf 2885902347)) (node (lf 129753983303844) (lf 918821190637289502) (lf 129753983303844) (lf 129753983303844)) (node (lf 134705007206549) (lf 1144052858045300820) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564533) (lf 675618012652552206) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 123154228576334) (lf 118753161871416) (lf 14161191059)) (node (lf 1531963) (lf 1135001672419672108) (lf 1531963) (lf 1531963)) (node (lf 1558312547386998810) (lf 1044959918052671508) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3260681) (lf 693635708623208468) (lf 3260681) (lf 3260681))) (node (node (lf 102815008776331) (lf 1008900880973791260) (lf 102815008776331) (lf 102815008776331)) (node (lf 127008023060679) (lf 9298167918430513791028) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892579) (lf 15234203696) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 7674539171474529533974) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3359083) (lf 7969930273233320935450) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1135030259721961500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223437) (lf 954875276826361932) (lf 6510223437) (lf 6510223437)) (node (lf 7449927727) (lf 693631312187310092) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000833945388945089052676) (lf 139648580173829) (lf 90163711967268) (lf 81000833945388945089052676)) (node (lf 1071952929991475342) (lf 9298122870339612098590) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110882003) (lf 1144052858850607200) (lf 122610110882003) (lf 122610110882003)) (node (lf 139654554501334) (lf 747675606019473422) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 117110136283283) (lf 117656804687958) (lf 122060286918716) (lf 117110136283283)) (node (lf 33538661785629) (lf 8486340039101441851438) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103053766869) (lf 1022408385213284378) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227925) (lf 972858889278324756) (lf 3227925) (lf 3227925))) (node (node (lf 33537051025421) (lf 139649654046748) (lf 33537051025421) (lf 33537051025421)) (node (lf 7047094345) (lf 963882476215304246) (lf 7047094345) (lf 7047094345)) (node (lf 135805726941383) (lf 15235530808) (lf 135805726941383) (lf 135805726941383)) (node (lf 3350935) (lf 747680005273993238) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171591) (lf 3506547) (lf 91263491948576) (lf 1171591)) (node (lf 3825606697) (lf 783713200205316126) (lf 3825606697) (lf 3825606697)) (node (lf 6107619411) (lf 139651667755084) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 1044912086343483404) (lf 958515) (lf 958515))) (node (node (lf 81605370723245044590043142) (lf 139649654775854) (lf 1044926379994775590) (lf 81605370723245044590043142)) (node (lf 12550824099) (lf 6862999537914772619308) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 1022435872064864268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 78069084061710) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532435) (lf 126452897726564) (lf 8560262136579375169606) (lf 118208171532435)) (node (lf 4765294659) (lf 1144034163797213230) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 15234170912) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408159) (lf 936830091722686484) (lf 3408159) (lf 3408159))) (node (node (lf 1288046537603203086) (lf 119852807667740) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 5302214723) (lf 139652338729014) (lf 5302214723) (lf 5302214723)) (node (lf 860233) (lf 1022431477910601798) (lf 860233) (lf 860233)) (node (lf 3490125) (lf 1044917583901818902) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646727) (lf 3539325) (lf 114354578456608) (lf 1646727)) (node (lf 11611234443) (lf 963857187447685150) (lf 11611234443) (lf 11611234443)) (node (lf 12544308436063486623812) (lf 138546787418190) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056419) (lf 1044912086343712780) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 17046741046) (lf 107756703416368) (lf 5436088337)) (node (lf 134152566751380) (lf 8486340038001930223660) (lf 134152566751380) (lf 134152566751380)) (node (lf 103971162662587912732344344) (lf 122055320952846) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089185) (lf 990900779202691086) (lf 2089185) (lf 2089185))) (node (node (lf 5973155865) (lf 918821190502694940) (lf 5973155865) (lf 5973155865)) (node (lf 97926090784102505085681668) (lf 8264979113515059462196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212121) (lf 1022424878559035428) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440941) (lf 990900779605344276) (lf 3440941) (lf 3440941))) (node (node (lf 10625473221738958618640) (lf 963882476215304220) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 114912724082829) (lf 8265060181606887161914) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133264657432618) (lf 124809469689944) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424599) (lf 1044957169407819798) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 120956614279194) (lf 1138821)) (node (lf 99517413499043) (lf 1008923970718318620) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535523106831) (lf 9298140900131284402234) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 990873291277369356) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624254603) (lf 783713205641134110) (lf 122059078811680) (lf 13624254603)) (node (lf 129753983254668) (lf 918821192113684510) (lf 129753983254668) (lf 129753983254668)) (node (lf 9003002018649834406036) (lf 1135024762163855446) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443416757) (lf 7674521152677973508110) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013756563) (lf 138547391594574) (lf 122059749982264) (lf 12013756563)) (node (lf 11585104750433446215706) (lf 8264952088618760306734) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 121510733373595) (lf 82470016253974) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 693635710502256660) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868939) (lf 810743593928343580) (lf 120409073868939) (lf 120409073868939)) (node (lf 8486466154191170060422) (lf 139650057142324) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280644) (lf 124808529051696) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277113) (lf 747680004065984534) (lf 3277113) (lf 3277113)))) (node (node (node (lf 172037) (lf 3539307) (lf 990910675612794906) (lf 172037)) (node (lf 8486285992611741450374) (lf 17046470684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 123709085556937) (lf 139651667574860) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718383) (lf 990876589812301836) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552868493) (lf 810742494416699399) (lf 936838887815708708) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 1144034162723471390) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 1144052859253260390) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693418338862825560) (lf 891790796242812942) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 954862087049461892) (lf 139652339130454) (lf 7674737355146901635140) (lf 954862087049461892)) (node (lf 11658617006051033448476) (lf 7822338317239982850094) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 139103053717709) (lf 1022424877887946778) (lf 139103053717709) (lf 139103053717709)) (node (lf 3162391) (lf 738671706776043540) (lf 3162391) (lf 3162391))) (node (node (lf 33537050976269) (lf 98961281417244) (lf 33537050976269) (lf 33537050976269)) (node (lf 14564270279) (lf 139651667558454) (lf 14564270279) (lf 14564270279)) (node (lf 8781695141208057757862) (lf 124808529051708) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227973) (lf 990883187553255446) (lf 3227973) (lf 3227973)))) (node (node (node (lf 57349) (lf 3424633) (lf 120957419438112) (lf 57349)) (node (lf 15637749927) (lf 8264925058224903012382) (lf 15637749927) (lf 15637749927)) (node (lf 14430150867) (lf 981901273039798350) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 747674507178983436) (lf 811091) (lf 811091))) (node (node (lf 783705509597364358) (lf 1008905281503756340) (lf 936839987327369254) (lf 783705509597364358)) (node (lf 31339638579237) (lf 1144013272941756460) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 1022399588314824718) (lf 1777753) (lf 1777753)) (node (lf 1711436586065690684) (lf 122055320535054) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 963857191877664902) (lf 17046470663) (lf 999917878491414608) (lf 963857191877664902)) (node (lf 14161584323) (lf 1135002771931299886) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708973726) (lf 124808529051680) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211553) (lf 1044916484390191124) (lf 3211553) (lf 3211553))) (node (node (lf 122606218076303) (lf 918836583665713180) (lf 122606218076303) (lf 122606218076303)) (node (lf 13758980291) (lf 123152013983798) (lf 13758980291) (lf 13758980291)) (node (lf 128108541313192) (lf 1044959921408114758) (lf 128108541313192) (lf 128108541313192)) (node (lf 3178833) (lf 122055857504278) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646725) (lf 95666571690012) (lf 127550328602656) (lf 1646725)) (node (lf 26941055131685) (lf 1035914782559354910) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486509076) (lf 8265123246295321624660) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859763) (lf 1044956069225103372) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 1008908580038639674) (lf 14764441648) (lf 14026940557)) (node (lf 31339772796967) (lf 1144026467081486380) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509769) (lf 124804502126612) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195139) (lf 999913476015652878) (lf 3195139) (lf 3195139))) (node (node (lf 118757524684948) (lf 86868129726492) (lf 118757524684948) (lf 118757524684948)) (node (lf 117111747322053) (lf 8265060178308352278580) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321433) (lf 124809335046180) (lf 15101321433) (lf 15101321433)) (node (lf 3457327) (lf 8560226080294565445652) (lf 3457327) (lf 3457327))) (node (node (lf 10625756950164750401552) (lf 1135019264605519900) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 121510062301381) (lf 954865381221711930) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 127558584336488) (lf 1941675) (lf 1941675)) (node (lf 3211609) (lf 84666422132762) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p32703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36c05180a50c1d4a3628d81a4a5170e7c2cc83630d054a26304827b04f21a0c234c46908d600ea943c6090c0e02ac9025285a1aa43bc1818fc4a50303f4940528386c20e72940c0a501b90a2630f8219051149fe3658caca4fb017426a527b8b3618241138298a4f30f4c2168424a4ef117c2505275877e0f141b35273835a06e471f4f339f0a06e473e4e819e6a3a0420f8f32805701d401582269ef33df4747841f1ef149c68038fad039e3b0a91bc0270052068a8d6c6c923591e8e2c886370d5a1e8a436d23710d91e8e11985aa8e1f1c3c3d1526f8d1e186c36dc6c90db51de64258778a4db0f648bc5187871e377236ec6c90db9403613591869e9340347a481ad20a91f7642587dca4d738e472581b31ffd38e60d681b91c7146b68d687a2897312e434148278d9a09ac18d479385d2209c42587928eef209443087768e131c24332477d90f21df2934c2191ae9499e1248d92a4ab4954037526580de495405c5263a3da0fba930c84b104d1c5642c871500dd4916922806ea49301bc924821aa4bf209443088708ffb1ff439fc8670e7d4976419880c90a721bc4298664a4b7107c92cc4ab1229495e0fc894992921d0a3ffc7ff0e6b21a439a52558e3e1c4a929c76103fd4946082814aa49f05ec0ac479790c21e5a926c69710ab218442a86648f1f21bc3c7480190b22002925c75d0e53219c394494990b21d8238fc8690e3d1fa63f4847a928f251c4a4808ca4931d9c389471780de1c5c4015245a48a1c52923c801248b21643f041a792ba258404641a5834e00bc0d244a584ce0ccc18f449d893a19ac252524383de15c2920c36306b6126a3d6c7ad0f722042403c571088f111c40352318d5e48c28fcc26704da086a3fbc8610fed177623085dc906f17dc32491f9106d20e6318842f0bee20e421051a78d9a06248d3523f8f721eb2419c84b106547d636691f4a47b466c435523b8d9a063c28b5239a40a183a91bc86f102d48d643587d990f21f628fbc59123ed48ce303867d0a5548c60a3830aa45f0e3c2d4522d8cda0b5c24d837d007548ae31280b3233148a61e3808ca2e70f8423085350a5545c636a9171065245cc16b82d92421489e22b8512a44b1d8c911c71700dd45c636a860d04f209ec8b8479d90b21e7241cc83910de1f6a3d0c8130f41488622b84b0a43b13e490e47738b6a1782387c70f0ee520f641e85f6a41b1b5434082d705b2483429647078e0e21b290fc42f0c99487622f84d6a43721e440351978daa067c1f39197103b1b5413d819f06511c2e385881ca43304640b052178d36127a284c4e10961141628280890a11136e23184650075135626d867309a916b62c885aca42b165c2cd823ea4271c3c41b85f68dc31b842fb886b10f220da407c70b101d20264378808a4230f9c906520f81520674906c3e50075482e1f183df0075482601b81a286cb02a41b281210075481e3148296a40b16642cd803aa407119c2ab852ca40321cc3eac84b0fa947fe30c842f07a602cc1f851fd8c9647ee436886f10890aa630c82a90c961df48fcc87910851e0631591cc8e1b1c343c0483190c220c2154c26505720aa28bfd17f0bed47de1c785aca3eb0b1c18d51f38bd617d432682a5084947c613582c7064547be30a86d98d921b628f6c80710f21f3a8f5c80710f221aa3bfc84b0efd47a607180e1005e02040ad51e7847a18f412051e580b608f431e91b08e2f210438b51e386b60e7217ec04904ba082411342f385e619b417e51e18e6a21a43af51df88ce149a8eec0ef03ed476e08b81150d0547661de8444897f19d434084d2896f12dc25f8682a15f476485783b7214547661dc83b52151475e1048224a3ab0bcc13085e0a3a70bdc34f8384a3a316641c151cf84ba0a5a847d08f07520e9c848508fa1360ebc84750a19aba0ea46af5099a39e42841d39098a39f0eb41d9908ea39b1b5413a860ea397044c09d51c984ae0c528e3c1a103460c9c291860ea38b09c431583e10c1d470e26684c90d0547061de8448a37f01741e0808ca37b0484022813d237711840d151b98b2e1b443588682a36f030406191b58c560a5a8d9c3cb0bc5030602280c08ecf21a43b351b184ba016c1048240a35f0054004800100de0e4438887c790ce1f1a3d2c32303ae1d5e3d2886f0ead46b6387886b0dc146ae36487a30f561c3c385886b101e145428b86550bd21b828d4c0d103a5469e19086630a31469613a8296851f086419b828e8fa71f4c370886b0e1e1e8c428831b0be619923e9c5e70bd6199418d870990aa21843d3428f86ea1a54059858f0b46209438487770fa60a3c2fa83f2a347020428351a1889e1384257519f832a066401d519d88ce1b4c29683e50739466e43c87a2888f21e440a4441888202142235199885a0f4c1f851978d0214b28b7d16f0a590a3e312828ea32b18a414d51858b1e1a5c30f9184a32713842b651918da60f84295518f8d9e189c1f086e70cd614aa8c6c18f0645462e349862306721b6a8c4c86f0f490a3e059828ea30f0b1418d51858432168a8c1c3c70bc546060c7826b0a2a198c19147df8e52219c3ef517f90de20e28bec6870c421b6a8bdc2c7064145e636584510a2545de365818f063d45d634d86e6a2e714ac3408328a2e314ac8b7c46d08de00ea2eec5370a49176e2ed808b0bb9) (ReplayFast.packedGroup 6 0x4d0e2288514a6831a4c94f5289a5120ca299fc6b50d054cf62f88512a677026401d53398c461b6299bc6870db14b3e34992cea66b051c27184b0a667138c23b533182f20562997c33b265b1a4c36e532b900a1b0a155c0d10c720aaa994c71b10d54c9e19a91ab0dba208c43585f52436145a912d22503ed4c9638a872ca647022c043850ea6430d6c250531f81a218e493c4509889e142298ec687253d4c6e306829aa633051c3579220a62f0f64068863908494c56163831ca62705ec0af5239833e06741939238a62302141c1530f87760e0a986c45f093d4c2e34f82f6a6130df424d53078e162192982c08108954c0e0c1831ca6030b4417b52ff9fde073478152fd8102143a8bbc46122e614d40cf9176a5f70b4434152f98c361a3c36c52f78146038a97ac27b09b54bce10f8296a4a30f8492852f18d322152977c38b095d4bb62e1838b0b754bae38386d8a5d3118424d52e78fe221d2972c35b07354a4694f842d252221d2971c6db25c348f418e52df83064a623fdc7fb0cc94b7631d86b1077e0f342dd52db8c761ac42e085bb25b3097c2f252d788be126a96ac38309354b4e12f823ca5a321d436c52cf86761b6a966c691253d4b2e1bb87b700dd4b2642c86bf258f1fcc42d52c588c20dfc29a849aa587028406d52c18e0e217295fc03707394af63fb880a8f171e2c38952bba566145a95cc0a101c54ade8ed813aa56b171c8dec61d23794ace8f586daa563188c36d52a583de061495252af829a4ab639f8702a557028406e52a98a6a4a9e2308524a54b1454951c4470add4a8623b87f110514a7e31086d8a53309ac94c529d8c424a3c94dd1eb0db14a6619a86db063f48f418f529781fa038294ac4eb0ad94a4e0e58570a5231c2c2b6528f88ae49961ea8512a4a314c429246e18d9209ac19a86e0a45f14fc1c2522d87b2144a913c7ed101547e608c8158a3e71a2c27586bea3d30f5428b51d38a96471e2338524a37b0dd42cf51b789ca1afa8d3c26b064546761ad839ea31b1bf4381517b89c61afa8bcc3d522f145de16c922ca2df07848e3500d807a499241cc3d3107138e631c91f290f3012c8e947a58d9a1e923e9c6c90fa521be133917690d3015c947486787aa469a154c2b905512186369916e90bf01148db48598d5648ba42bc05d23392146366918c909706ec71c48498d9a4032420c05124a120fe02091f8894b1b34252483d8d96489a41dc05923d120b604d91bc863f1b3418f459f8b1e167a096c03f025916a62c885a8843b010410e421b8082086a1bcc04306f10dde021837686f7010c1bd40b5807a02d205bc03d016d02e601e80b8829b01440a6414b80a2052a0a7c051029d05260288148826300fc09840d3809e034a06ac04f01a9035e02780d6846f014c11b423980a608e211ac053046904ce01f81328477014c11d412f807e04ba411c6cd22f50e4e02a8392872b01541ca439180aa0e422d5c5910b551dd643787748e9f21bc3a747d190de1f423f5c86f0fd5207e43788228e3721e438d47f390f220b23f1c8790fe51d5643c8754803b210400e47c190821f023b7c8410edd1c8e42087228f1321043c4472f90821cba3e5c8410fc51f2642087ca8e03216438047bf90b21efa3b6c8590ed91d0e42c87428e6f216439b47b990b21f223cdc7b90f351e563dc87948ef71ee43bd475b8f721d6a3a9c7b90ea51fee40f87fa8fe3207c3f847d7903e1f5a3a8c81f0ea12096425883c9027212c424480590c2217a3c8c8610f211fb643087ec8f8b218441247b78f6e1f123f3c7b710091f963db87e48f9b1edc3e647b590261ed23c5c8130f151dc640987708ed3204c3b446ff90d21bfa3dec8690f791ebe43487ae8dfb219c37e476b90ce1daa332c8570cc91c6e42886648bef20fc2fb4719907617da22ec7e708b901be38d806e8e271c6403747118e2601ba381c71100dd0076381801c8e0b1c1400e47018e02007237fc6ff00390c6e366831a86471b34191431d8d9a0c72190c6cd06411b7e36486dea2fb1b248be45178d96145a289c6cb0a25145636585148a331b2c28c45a18b1e16822d1c58f0b450a3e312828ea507017494152758b3249d2927c059249d479612e91e4a3cf016c8f351758d9e45d28f1c05d23c5481e13a9206a433016490c52038da6480a8efc6d323bd475e12e91d6a397011c8e5423d80b608f211fc05b047d090602d8240848b016c122439f80ba0e7a1d1c05d07450e7602e839c873701741cd43a180ba0e82121c05b0485089602482248a531b4c29445278da6149a296c6d30a59149636985248a571b4c29545dd8da617728c7c539231d031602280c48187011406143678b320d9a09fc047027d04f6023813c8277011c09d40df80ae037a071c05701c517062cb85c082b701640ad415d80b205720b0c05902c1057e02c815e81c3015c07040db80ae036a06ec05701b9031e02280c682b301640ac4141808e05022dfc5970b7d16f62cb85bc8b77165c2dd42238092088a115c0490455089e024822684530124114438380960e0a1c0c04b07010e1e0258386870b012c1c2438980960e22194c6d50651462e364918a8dcf1b3c373528180ae4a0293fc6c924fd45ce36991728057012401552338da648ca90ac05b2429474602591d0a2ef0ccc0c791ab22ed1bf637e801ca51f)) (q (ReplayFast.packedGroup 6 0x6f466154d7a99634342b58dc129a637eaa6ad4d51b4e092c6c954d584b2093c6c154d1a9a23722a4ec3bf2939341668b86471a0934366df8def1a1a534e0dd94c6a9a306ec1a054cf9ad653366f6856b1bed532e687856b1a1953261538cfaa98f165ca6147fd82961ff427b54c5822604faa61c5cb0ba228eaa60d1cb00e6521aa3dc17928f552fe39480d2946b165c51a85c7146552f66da86bd1be532be2e585d1195d52ee8cd878ca97300bc06154b78b3a356aa5ac167029552ce02a80511a4d52c6061802f027552be338867d0b2e16641ce84d8a95b379c2b58df2a95717d428c54a98b36529e1308226a44f489c23d54a5886e0dd46e654a38312528622b8514a93f16642448384a4f701e404180ff24f552762cb8599097a0e7aa4dc3ff29330f0c1c15487808e521a9d6c3c92759525e2cb89cb0b8a2722a4ac3c301fe100c225549399b206e468854919ace33640dc81af1a2251cc6a453e581fe4f92a3cc71528f1523e3c582bea91b03fc221518783320654902494b8ce219f42cb805900ba252c26e8933230e2462174c6970b3a0ba2a45cd571aa20b9467f54899bba37dc2558d2ea90f044ca42c09b2409520e2cb94818112021c2ef547f891a4df2a3ec3d90a2d13461e084d08e2f1c5c27b547b822204ea3b9c3bf0a15134612f87728997132c2688682a8f31d840fe5477822205e40ae539d88ae4e72a3ac5c125a616ea59ec43708662cf2012d1730a6a00928bbc62b0539009601282d10d0219b48bb837d094651ce0be91caa82b1a24a0a547187c214c4294520d8d02483213cc60d04f209ec430546f88ae1462a36c3e10a4951ae2cb86b526bd51a6250840b093d4d7e22f935ea8cf115ca3148598b222162a32d1eb0a31518e36c91eb2459111e2239294a6574cac40c54618d4e1394a2fc6d925821afa949c43307b218c430a86d910e621ac43a87dd24361c2c21292930a2d4b46407861525a151762d486bf0716137c269545b806a08f2a2cd4310c914b2631885910b964b22a2bc7f310d5515643988130c91514e3249451a3f61b62a27c347136d483629683e72419513623384d2a897087ca0d54498d6a134a929c71524a5511e2e886bea88b14fc8ba54438a6e45d2a20c3e1240550fe2a591dea87b213c2d0543b8a964942a1cc72101691e1607882bf016a1c7c3c25437909e1afaa1ac6bf258e16a23c7c78f10b950ce3609431900a211aa17c6b50b7550b6930880ca857167c1f787d78fae20a2a14c2c30e35509e916880f10ea1b7aa12c8190ad926c634489b0a847099c18d54218dee26da97ac68127f64bd4194541f8cea0bd2a0ec54b09a5506e16882f4a833207c42254178ba2168442786c0a82b17442cf53378c2a4cda427c81f10b91dee3bd884ea8270a7c14d821f04ee00eaa08c3350dbd503e2e2859ea81b1a4c19786daa817085414b5409886e15b2a03c6910db11e6e3d18233106a1e6c1854153806a00bc0a99386a80b03a40e581f6a80705743e6c11d02361a0a00cc0190022107c06a83910e631f34398540183420d0c06d53ff88ea106e08281308827106c2fe8412a7fb103c1fe860ea7f70b5c13c8328a7b70e9c1ab812f27b60dda9fcc0ef007a05b409987390e46488c00480b6a7ef00f40798702a7eb10041c153f38b62130c1cf53f181de00f402881050e221cd49f7c1b9025d4fb608381ad025d4fae3e687488f6f11d41ab83768e4f0ddc3db8726a7d3178c9f3c0870a194f96203844aa7c7052400b8234a5530f8495453e18cce19cc24f53df8bf2180c20b53dd8c564d2a9edc7b70e794f66045808308914f5e08c924ea3fb18548fe53d5875a1c529e9c5fd0c1a0a5a9e8c62908131a7437343f787ee102430753cf84a6010402881692445123e0b8810509560532241c483091e1a0a9e6c5890a194f2e08f8682a793041409753c7841a089a178c261006a476c1788226a78b097411e4725892204f2035c5830a1d019e035806700da086c3b4873b0e4a4f0e096801101694eee03580670026005c9dd53c18b6217829dfc4a70a0d4ef6089813ca77702d49b3812ea773133c1cd53b78136030a9dac0870bc94ece2c48442a7630d6c1c253af891a04f29d6c4492757020428653a9891e0e129d3c09901f603729d2c09d274703fc06151fda3fa1b629d0c1cd02ce4e4c086872d0e86052a11cc203047216942f05229809648a29cfc46709ad4e7635384e5095d4e6e34f84db09414e6638d885aa72f497c2cf539581d603a48355393812a03529c8c0f701da3ae29c7c03f008601047a04e87807e010c743538d876a37ba9c5c7690e254e26345868d17194e1e23484d6a33b0eec8ce53858406086a9c1cd1705ce36029c0c6e30d360e14208537f86060ab29bec17d02814dee16c8328a6f30e2c213537789c204ac227847aa6eb02b414d53738136068a9b8c0a103454dbe3c882eaa6c304ac175450989c24d84284536d8d0e1b729b4c33d26d14dae2279334a6d31a4495853678e461ce21f9c3d507e54d961608328a6c704640ad53618ade1f8c40a430985860c22155c26505554d7e34f8682a6bb020409e535b879a17929acc2190d2e16829abc2c310a94d561978848a6a71a9442a535184d621429a7c26b102248fc428534d84e20a6a9a5c2710c1d4d260c78320a68f08641745345830a) (ReplayFast.packedGroup 6 0x1f1c3e087e72af613daac7ce612b1b102c87f558b805e0302ac4c1c72ad255baac3c5b504815616253839aab0715ac87d83bd073556069558ed8aaff146c2a1557d83fe07f40dc95551cc125264a481fcaaf701b4123835707220e541bb85a5085a17841e590faaaf354ac87b5577879a55d6aac850ca7b7102c0614065a1de04447a78119202a01a41238103006a00dc6cb8d99049a094c12d90d52172440c12085b50b6643e43e682fd0d3e54ac87b9575011205ec87e906708ea06b49ed83e900c955d612d9103048e00d412690d5048216d487c803704a642e46cb8d990b661f3417e869f2a5643dc1ab82dd0b4a04447a7806d00d2040caba90fd08ea04c439987c7072a129c0af81e7220155d612d9103048e4d6aab9c1ad20cd55c61588ed8aadf037476c556d87d20fb40618e60aad7090486a406582e200dcab38103025e1cd43af806503fe15a42b5844121f555a60e681cb1f8a046480a556788e211d41c090f6aacb0d6c1dd8380aac703cc1f680b6aac3024c05b555f87520e4292bc1670392495c0a5555d88c214aaaadc3bf073555662bf9100aaaf077c9d35555838e0734aa9d3a71db1554604c80fb0185553e13091beaa9b04440ae554b88c2149a45cc8bd11720232aa4c09b10bd551e08993aea7ab01549ea5545804200a40465543841a0b6aaa0c01f004e0232a9fd1db02794d8e0ed9362a7871c7c9e1553d80a20724912553b80a2059438187890e7e11c49df814caa730d741c15537879254d625e839aaa67102c2448380aa6301541ab92caaa5f0f2c2c3844aa7db05b49f6409d813a027c307536389824d8a283c3c902f61304283552d807e07fc3af87610e6a1c54005812eaa570f1c1c25529883e03523c4c03f0f11549e01f8171076a1e22a92c3570b4e0e4a392c1130e494d8e0bd9362aa4703ec060552188be1372a8fc3c927650d7e1af8386aa3b0e9404287bb0f6e0fa4061551b83b64d8aa8cc4ab0295545e08382e5025954561e385e4aa271c4c3d0c7a106291ffe09787ff09ed544601980dea75f05f49d751a3810a468aa87c24904060872a3cc0f528f147860fc91e1025d4b961dd92e4aa13010c1d89222aa0f0f0c1ff84950701383e04a80d29097212c70781b11c31540e34e82269a0b34140de81b119895406304859b2a1a030c0419508a9ff12ac69854f3903e20baa76cd43036253caa75c0a124094e8607493a09a8735142b58d42a9a337240d88d4ea90b5394a4254978ad636ca6b9cd011ae636ac1738d06a4cf1234a7e51d199fe05c46b14c8f8b96323a686c8131019252e2cb85cb17351ecea758dd5075e37ba3d8d4ed24ce36023d7c17502da343a3c4d2230e7204ba1a0c6290c1209f436b949729e21ec44a59511052e3434a7f817323a2531c6d38d4f04ae03d48e78d3129a20d043d987af0f121d7c15f940503ee0a8467d81c729a703ec04c80daa9a30b74171947b1a2d473e0b98597021a07240fb875d0e7e052418191b11b25343631486690dce473c0d894f51a19473e6a78d390c8e53d46a14d0daa1e3722682cd3d035e33424a5c6090c520a6c31486091296473c043808300ea166433486e70f6253c4a4b829d0ce219f42cb827d0dae026c9db9487240a14f429f84070232143c6868d05073a1364a6894d32a0206eca818daa929718a433486e70f62541c03880732a224edc29e853f0a72101c287923703c2252aa88c6292a1b182414d494ba99e252aa83c629112147260de91c919b954166d581bd199d0a76024804505391ec63148077011622443d851d1a98e37228e4c6bd19ad2246304867f0b3619a414d8297290e54123d8c089010a53c4a4b86290cd21b9c30487b119fa221414d91c90362353c69c91d1018600bc09e848d1121474620386471a8547260428dc91b2e472406184072a194726044802f027a123435e8dc091231af46a248859b5606c469d47b18cfe182419483a5011653c4a4b86290cd21b9c2cb859b04fa1b5c14b91d1044e0b74a7f8173298e37246ea8da70086095c07a83410f621ecc3ce87150f124724028888511220afc35282c70f3553fea638db8a92f18a433486e729fe1614a83950b0cfe0bdc304859b05360a5ca5482270106021c2879445276e525aa87cd972a1b191c6df54978cfe19a417b8d571ab235b46998cff036a0b8ca4b550b82fa12342875509844e0a5aa83d4ff07920f34a6d522fa45e0e0aa82c2f7044d4746304867f0b361664334829b052e102ca6b91d105ee022c11355038b2e176c17186bd1b9154066d98dc105c6343aa7fc5970bb6355ca7d8d62a9fb05e4088813ca9f71af46b64d01a9f634241708d00a9f70b8c1728d74a9f3361c1718d02a9ef021c1108140a9eb161c9f254f39b7e15ac6e054f18b2e176aa77c407018553b612a824f1add53ae1db83b31b9953a6101924899fb53a40dd81b119f953a668481ad1a79539e38a87110e424f0e39a93c293fb27f42e389faa9af12542058386a9a7531c28294d7142a287c2718dfa9987330c66881b91a11330e0dd8cc2a9a3535468694d31a0a014ca6894c70376191c6cb54d182da00fc07b8ddf29a20ea43dac7b50e25539601380710185538ea638d4ea9c352e409e54df9bde15ac6fd54d39b0e364ca698d02a9bb014c0278ce6a9b735b46af86471aa9536604c80de9987))) (q (q (ReplayFast.packedGroup 6 0x54a211cc7410e7e1cd43ae812f03f211c42b4850e81af419c1e6811d007e0194081803502f63f1487782e5025a1ccc39c87290e7e1daca9a90f904720a7cab8823d24460a841588ed92ad2035c1c68840853f040c09687330e7e419caaa8148847343549428238803704a408e80691e9e01940818037053e04bc39987390ed61f04285874907d2563487b83b12a121edc1bb90f900360f0426885e121aa169411b82a120ce03a4a6c8ed88e933d3c034811d025200dc14f850b29710f2e1e585e48a17019408180e501fe549c87d429f88e211d487b90ff078e102c1c041299e9e01a408e8e6102520a7c28590fd02e21d242f247e7873643e23a4c06502060e941e5956f0f11142e01b83cd275243dc2858fc502ca0194a9a906721f20e9c9f8450b879a04740328103005200840bd808d01ca123c3c483a721f21314aba429f9e9e0a7c247c16f21dd0a7e730829f01de419a14fce61025201a40818f4f023a019401b8789074a0a7c1f4850b0762123a285cf4f00d23984094829f07d2047408180650f120e9401b90fd0a1643dc1c0848921fd142e01b83a7075e55ec87c448f870643da14fc11d020601943c483a5025e1ce4391802f006e365c6cc80b7002a024c04890151db20464090811f1f8a1a0c14f90fd27e643e41d490fb01fa077406e429f820601943c483a5025e00fc01b829f21f216c41ce41299e9e00dc238812921fa11d4abc412988e201a403690b91e9e43fc1e681291f8a05ec285412982ca00fc081906701de04a409682e521dd04a602883cd00ca00dc39c92232a6a43e41d383a921ee43ec1ff838080d301b47a7848f025211c401f8065020600bc01b9067035a06e480a8e6121fe04643f38fc500a201a4aaa874921fa54cc87b887921f60ebc91187630e8a52d425385050ad255f243cc0ff080e4e9442f474988ea559c20590f6891f3d3c01f8065020600bc24781511f8a059483381ad0372405473090ff2aaa21e487e874921f21f9c8f083b5076243ec87b83ff274547860b28051007e0194081803724461d8c3a294b5094e560cabe47e781ca03dc9db840721f51d2602883ab095654643a2874924461f9c0fa84f690f3419caaa816500a200fc0328103005e00dca9990f72a6a43e41d388790186020407292232ab21d1428684a7296921e61d383e9080e54c407b90fa853f0eac9fb4295852a17fc14f448f80d23f140a8c1192ae64052034c3cd21fa05c41e390f7078243e41ab83cb21f60e940428103005e12ac03487c70e7e557ca8c841f261501b60369066823b00d4a8e406d891e01b47e28119202a04747a78065006a00dc0d6815121ee0f1ca95838310f211c411383e905ba1a7c9fc94691cc105467a7806d1f8a046480a81ad02da123c03281030052008401a957f23c243ec1e5808d02f6054487e84752a3a1e2407780e92aa63982a8ec05500a643e4ac390d4a3c355fc247806d1f8a046480a8f4f01ee478487e817b079a54728f0c0f7035a05b40328103005e11d42b5878923c2013c985557f9e9e01b47e28119202a06b40b6848f00ca040c01b808501020394a8e90fd08ea1e2402a90f927724402a8ecf4f00da3f1408c9015035a05b424780650206547423895590f12143402a84c521f154760368fc50a17142c8eac4c1220101ae23a90fd00d643fa247c06d1f8a00dc6cb8d99074a547487c848f21ee0ec487e84c5073501b601b8d971b3201b487c848f21ee47541d883af21fa55ee87d9537aa6e44028eac06d21f24754a9ac3c1278300dca9a9100a3ab43f46cc8d9700da43e424790f707823d3c0b28051028600fc0328103006a089c16e82d527fe1ccc39c873f0ed6488c07291d505ee16942da866b21aa4a1409181490476071c0659580a73700bc0148021006a4e6a247c3c1005e00a40108035006e54ac26d822705aa1a7c9e0868280db3d3c0b28051007e0194081802f0052008401a80372a3a123c87e806d21ee0f1ca95838308e2136c11382dd0d3e04c424f94690e720ffc73092232adf03cc87d406d82ca00fc01a835700da4fde255805100ca040c01787330e721f1c39f92230722546407280cd2617071cab7448faa3a123c7a7816500a200fc0328035079a21e487b83572ae21c0c3e3822726160b548ea85a527ee0e52ab8c143006a4a14833823d01d255c2a8ec3ab074e43f443c90f6891f00d42478226a7d7101c87f448f85aa3d3c24790fd10f243dc1ab83cd02ca040c98591d50b4a4fac9fbc4a72b254fae0a693eb072921e61e68035006e089c16a8878891f05940818035006e123c3a0873527ee43dca958471044e0b7409853f7891e1d0439a816500db55fc9ff406982ca0144032802f07960f1c87d90f727ee54747304065806a091c0328fc521de094c12d90b9220655ec1e083cd078e43e487e90f700da3d3c034957f85ba089a036d0ef04b6440c12990b9049a435412380351b2e3664036557ba1de096c88182532172093486a8247006a365c6cc957b00db01b4178557baaf600dc877825b22065644a9590f71e9e093486a80651f8a0b7416a82f723aa199c335869d0b6a048c87c806921fa564c26e90ff0b0a55faac9d5590a095646abd930b85aa4c2aabdc03521de094c85c8247044d1cf614893fd018501b62d9824080d312ac036806927fe11d439987390e7a) (ReplayFast.packedGroup 6 0x4447a78007010e022c0b890fd23aa55d2010c021000e022c2538087022e55d487e411d82424f2a08bc021094e001c045803709561f9a05cc0910171008601090668173039c05b406b8522183a010c051000e020c032802f006e059c01090150242047c0898f4f007e01ac87d80f7071a488c3a29589108101ae010901502263d3c0b38103005e054411d94b50e821cd4097847100d602e487b406b88e2001c043808b00d502e6003808b006e0a7c1c0402182ce014408181c9296a1d1439f875d004202e487d811701de39840b3811d03f504a61fb80c2823b15a4003808301164fac2214117817243ec028816702060724a5a87450042001c92b856927b102e6028816702060724a5a874500421d0438f80070116019401b80f724ae15ac87e90ff00da43dca9984891cc20acc1c0406d80860ebc9114021800e020c032802f006e06b40d78f4f1cc243fc08a8117023a030c87b8407008643ec07b838d2445006e2b480950106022c26890fb08860fa405b93eb1cc1001e0328103006e006c0898111202a3f1402890670392059c00390fb07263b64074806d21fa008407f8e61007a04a487c8507296a1d1491183a7017243da283c4a7220215f48d1848d21fd04a600390fb00da43f401b953680db141c83383931db203a400390fb003604447e28167022640540e4805100ca040c01b812921f243fca8390f72a121d140364129a0ce0e4c76c80e9003604447e28167022640540e4805100ca040ca8c87452a1204a487b4507a0ce0e4c76c80e9000e43ec00d81111f8a059c0899015039201440328103077a0f241e190f921fa43dca8c95090e890e4e00390fb01fa0e4c73093eb2aa10e4e00d800721f6008487e812921ee04447e2906702ce044c80a81c900a20194081803701de06bc1c981f92a121d140a59519094e560c87c4021805200840be83c901190e4e09490f70086006c0888fc520ce059c02880650ec21d8c38a9509074a43f40be95448253001c87d801b006e02e6a8390fe800f419c00d81111f8a044c80a8117022a01940178037071a123c7308507008643dc00380fb0239001e28380070172440c01b801b022a045c1c6906701ee04447e28113202a072401a8ed90e7a43e4268841f0e5a1ee409483928e7b141c02190f7003600dc1dd873d0702125487f473d8a0e010c87b80650036044c80a81111f8a419c01b8115022e0e34247958e8a0f00dc00d8115022e0e3483380f702223f140b38113202a0724028806502061c0c911873f0ec6052c253850721f20e6c1df90fd0ad607f2285c3bf0119141e00d81111f8a419c089901503921ca40328037022a045c1c6848f1cc203dc88084d11db207a49d344d1812a54a205cc0370036045408b838d20ce03dc0888fc502ce044c80a81c900a2019408184d10e061cfc05c814b21f2129ca8c90fd02fa55da268c01b006a00dc021804121ee42e4a958137044d02e61e081030036044c80a81111f8a419c01b8167039202e21c6c3a5076e0ea4881838d21f1123e0d7803d01ee059ca9e438d9b2e36641d783b521ee43f49d493f30d050ace1f4956080d30154929401b8036440c03490fd0d7a43ba14fc3ff21fd04a62d285a72ad504769ed90fe81731cfc036d585029501a603490f9077e4f02034d06700d2006c8818f4f007e0194081802f00aa0eb403690fb079208ec05c8fc502f6551407293d50f121d84238811d0a0e440205cc02f1e9e419c03690fb047601a400d910300ca040c01a8d971b32054405c80e501de55c40748e6102923b643a3874121de1dc439a812d05ba0b9485c822305225364150829f056604a214fc3c907ee4eca05cd06700da43ec0a8802f1e9e08ec05c4151838e054211dc1b91cc243fc11cc0ff29dd054601795691db2035e07e80dc80db035c0364129a1aa169c11d40d7838e3d3c83380f7220202e40d681e1202902e602a80650036440c1d680691e9e00fc912906680db0154032801b22060eb40348f4f007e419c07b92230e724f543908103006e035c044808121de04a487b81510f1202e4238806c82a306e40a840b9a0ce03dc0348f4f020600d401b812d05ba0b9485c822304fa02e40a8ce612a6643fa094cf4f007e015400d9103075a019403480f70e221ef4017812881af3d3c01f80550036440c1d6806500d2419c07b87110f7a00bc06b9545078a43dc094c3572ada0de402a80650036440c1d680691e9e00fc07b92230e721c0c3e38103005e00d46cb8d990b3a42e4113822505ba04b40dc8e6121fe4e9c39e8ed9083e479ca9290d481af019400d910300d23d3c01f906701ee4f543b0808501ae15a408e957d1f8904762b4906700d23d3c0a881fe81af0154032801b22060eb40348f4f20ce03dc08180d71f8a05443c484710a1d035e02a80650036440c1d680691e9e00fc83380f724461ce4381873f023a405406b9100823b07249f6884108e24efa06bcf4f00d2419c00d9103075a03dc02a803f00ca1c0c39f93d50ec2419c07b80691e9e00fc0328103006a55f487f928d068608f406b814903de54ea06bc143250901b61f4838080d3123c7a7401b9e9e123c094811d00d201b485c8f4f007e019408180290042006c87e83cd20ce035c046957501ca03ec07f84a71db243ecab4823910823f1408c84c5202a43e404a83a9264a)) (q (ReplayFast.packedGroup 6 0x21e434147d3889e1f4aaf8c18f030628c2af7d08b0af64222af6c1b31ca557ae58c85c5163557a60b7847aabcf18e441247d38d5e1f4aaf2c1892af9578e35f8473277d57860d6847a8edf016c02e85c0846b08d43b78744881b18bc20655df87aa0fc2aeec62f0b961a942d5544d8d66513221cc43901de19342f683f0abb7492c0fc447d807e010c23e55d98b961a9436054b9810252e2aebd1db027d575621785a2aba704740d055d187ce0f9443c803b043e0bd2ae7c12508f557361c79156ab971fc433255c988ce1a0aae3c6b5250545ee345917aab8b211c32555c38c6231e2aacc68b2ab14cce2279332ab8318c4ad655bf8bea0c82adec375277d56ee00381ad0372405473095b9813606a2adbd08103723d82adac02f02791d4e3a981c2a2f71a9c8bd477b8ef61932ad9c0f724ad56c608e81a8a76b02249da47938c3208642e894170b4219743c955af8c26174432455ad885e1922ad5c6310ba2184c1ba842f2b534efca0cd4190c91569e3d395a58a3217c442a55a383122afaa93c5bd2a4e1702382c7690e09568631d86b10b79567e271847aab3b1b34405881110aa48fc2f98322ab370f141c055998092011414a559789e201baacac183031e28baac9c22d0b790fae1f5864cab2300cc01b81a098ab185c3098c54ab1f00dc0d553578d524d5a76ed06f1dba07347e5428d81661894146558d9ed239cc0dc9088ab13138c6515587837e4222ac2cfdf264b07347774fd5a0fa4c947ea55839caa06fc79d5581836a3ff2abfc27505a20ca2abec4512af70f6428c521f8c62487a906c2332a6510362e5864a84f309e4906832887f70fec206860eaaf31144abb54178c26505a711c1bb037a388aabbc3d50a3155d604e80c29c2f06ec0de8e16aae71aa44ee5571a876068aab7d4190c9555b638d882086bb0d741c3556b878a0e12ab4ceed211207347ee47e58fca419a904c0332411559e1ae8380aabf3fec0db8e468fcb39840d7901480df01bc3f2843caab31a9c27186c2aaab01741cc803aaaa703fc0a8553da8324d620adc17b02b554ee04280deaa0f541c29255378b9632eaa9ac4510a3154ce352862f0b9616ac96386c0aa631864146552d8d96114442945ad906616b2a94c3d50bee209491f880d10cd475604d80c48a7b14f48ea541b85a2506c08982f6a8370b44a0d8225010e04f417b552787821792a92c77f0f31507e333941ea5e709cc9795523a572038c0518328aa3b04440ad551982be05e417b55178c361a3c2d052118d020b54908852c8a53149c294846f2a2b0f9c01d550d88da0f94292550987c21e02a83c67d0c1d540636d923d23e953be19a833313215366a2293faa93f0f041cd54858d2e17449ff543b88ce50eaa22c031006a068a95dc3d5257550ce3318518a81b50cc325484f8c3e1a5c2e893ff109e4d629aad40d247a4d52a0ac5c50f45503e162832d26055016162832b2845323e2e88c8ea7ff0c3c35486c0a7f305b4a9652898daa4a2291cc6d524711ede2c387b68ed7117c3b547a184a61e82448c5fb11214b2635592c8a703189c9c053358d5e4cd2945c05d251520e630b8838a3031b348c053f781024ef292bc10d24ad4fd62fd9500803303b400c415380f6054a9f8c16727e14fce0b99404a663044499853e9879a4fa23cdc6ad0f354dae357936a855318cc15453a38c764e8a877c16f21dd4fbe0b7951689a303b426853eb81da54a29ecc04529094f2e0b693eea79305ac9ff522582f648921f1c3c327e902ae1f180aaa73704dc9cd472582fa1c929e2c2612a294f061e29532a70b09249c2527b8bf649ea9dfc61328294eee2fd950c90b318d442c53b9877a4ee29cac0ed27294e4607c93909083059442051f18d9a47c24d1d44f13454ece04c9522a7630eec9d853ab81f653629d4c3c5293d4e963139444a5070ef494151e5841247928f1c3bb23c5475e02491d6a7471ac4a3a5325839a3b9243cc2d510f14c3e0dc8f548fff05c43ff530ba47e21dc36e52fb8312145a557c559155d4aae19a8a14a51b184c6435285879a143a912c4c702b9479e1da80f90e05478607f80c6a3ab189c3734487890e126434151c780a205ac38a51a381fa45560ef92aaa2070f1c1c450f982ee1c523dfc0430f7e1c5400783768fbf1f7c21e50f7a776019a877c2e50265435607f8407276d42e696d85da9f8b072c7074ed98bf2181414b4d998152029c307487985a600ea3f3c20927891ee607e84428f6f110429f86fa8ee352ec175476ba7c2127498784d88e9321840ce803a8e8f18841ea83ee8e7b1b5497d45a387a60fba283c3bd07390fde24e849b0d3e472a1c9c085275501960328410871b0ccc4f442b390e649842d1429f8b320e1211dc613281d07ee23385550a490796333867505ed054604d80c0825f1854a0640ab817a09dc05541219e06457c20f915480cb18ac06084128043155c8e3401b82ca4f22003c007003643e40108fc5099e4402003c037000e022c3f3801b80423f140038087011600dc6cb8d9900360eac1d390fd21ee4ea4aba84c70f99006e0038083005e006c76c806501b9045e13e822880cb00847e281e52201006e0108fc502223d3c08c90152ae600847e28119202a015408b81111e9e00fc003806520ce55a407492230e2a1d8c390872d003607e208bc0211f8a) (q (ReplayFast.packedGroup 6 0x59a295ac26505720a325f0c31d17c21a2c37d834b068e0d345928bad14f6185496f89d886130c3c18452a18d16163cab648fd900a1a2c2c788fc8e1f09ac19880b305720c6c38795308ee3463c0f0965e863b0c741a3877119650aa62e5823305511dc618e8347265e1aa434592a1265e0c741a38771194a184c2e8868b05a21a7417a82150b424ad4410532f863a0d1c65b8cb3063a0d1c3b88ca525f221ac95ad21b24da31d218ec7710d521a2c95a86f506394ad66148a39194a1b34163845103124a16ace95a7295546b62ab86d3250a59f265ac12505e51fa634593608ee31b4c3b88cb50c52189c8d68347068632cc628961b16b64ad434e82d10fd146b63b88cb50c4e18a437a8c2919662c54163963e996b1dc418e834706862d6c6598cb70d164be431985d123fa21cc15c9261162a56f43158c50920309ac8d647718d521a2c4808771068e32cc65a92a197320c3c1a39417042a08649038b14996b0d0c1a38b5b0da61a74168964718a24ad43f4d2a12cfa32d23b8c901265e1dc41a6834918522d6c65986cd0b1e1fa464e965118a21874b2b88212b791dc648087710dea0d523b8d32f12021a2c1a58c2919662b14163940b17320c3c0958770a8170d2c34e964718a256ac63a532f920232c637a8a3892031a2c480831d068e4cba18ec68b2d060c74b36830f058604ac6588ac3184e1dc61968771281d32c609582c3061e1a2c19d82eb0f22308e43891ee92031a2c16e831d068e0d0c5ad8cb3196e174431992f923fa21cc15c9261162a545c13a940a863b1a2cb4194f3069659b4354868b2d02217418e8cb11586309c5ac858f03061b3416391f10f521e9c93088fdabc6215218ec68b2d022174b0a887310d649848cd88fd058e0cd418e831b030609ac52f48fd8d521a2c47e890118462cd42e893bf0c6659ac8fe86bf2a2e0dcc16482bb05720af4924c4f1249159b651b89e92cda28cab41c345069a0d246148a3916b632cc65b82c7066a09ac30d91acad03462438396151586309c5ac818323e15856b199614a9e71a2c6148a39196632dca798ac4acff060c971567d8b2e4cfaa17c63d285d59ee2178a089577062455d567986620a32b3bc70725f159d6187812b065a0baa3f4c26b058e1aa4345844f10aa1e9c8f8831b036a1fa2a79c2c7066a060c30d92e2a56b5054a7992b48e130b1c36587088237046c0b051ada35a0c6ab39c3332c3d59c63458375286d59be0c091f0acdb0b1c354966b8c2a1b2434586d9265221cc4389261100a578aad4c5d12b51564e31d86b12b2559a637a8be2ab3f1a2cacf566782560cdc7b4566581660cdc73956638be2486ca9a552d9012114428c85f12a590fae30b82b907d60a2a994c58f26524be29b0c30f05860cec9b0532f996e28e45cc830f05864cbc095833b26df4dbc43856618a1e1362906c30f24194a8664e8c51089e138c950563f84ce28e462883312b7a58fc18d556daada56f2942d28507330b4c9088399233d4cfe233933e978710bc5e1565f87c214e4b23866b0a49586eb0d8b14acbb00d40d052bd82561c6c95e4c05885e3012976c3d30c924bb421055e1abc2208ab2dc7cd02c116b62d687f8acb3119c296965923bd4a1635a855708ce137426985bb02aa4a1218ec2c723de21ac8cd831d23e20cd44d7565987c215223e9c3350fa54bae8bd92eb10b9595e3668c7516b65956135963ca89b1554a2654ab831252ac19156538db24cf6438886b10aa486c99e55e38d161744af154378ba250dc9df52bd8f1a0baa910c147030a488495e8514aca30f8429c8020a56b1a2c95a564f84665772384c18f2c9e14642fa85f10e122142b27c2c7031e5672b26c5cb0b51582e6cc81a88eef1a2c227960a8513184c15c93590eee0a22b25c2b91b4d592616282ecac8f189c8e254bb858a099c10c832129760bb2b22c6a70fd1590e6cc81a08fd31a2c22784e30e361fa2b20c2b90c950b7e2d082df0d8154f615c86330ba254f4325563fa3362082b1ec63907a6484aaf3c3d92bcd58ee34584f10d8605cc0b481d0ac7300743b156378c0a0a6ab1ac8710fda11eaa8ad50d2a2a149218fc31f0db958ce19a86dcac630f840fd562f844e0a52b16d1eb268558ae43892f8ac53184c4124c73a3364d22627c66923ae0bd25c1cc4f085e31ca1afcb8316fd0d761ae835f0a59589e30683e507ce0a7401d4b83885e2e0ab12c0c523aa027c29556238d661a0aae9c6d30d6615540fd91df0c0e0f9cae956218aae477ab0fc2672a01587623385550a59586e6288cb314720a3c5cc56198aae119c36984d703b257e4901551d835a3d9a17dc049008e0bea3b2c1792a390b3e35a9288859b0b3c16686fd0eca086a8e2c5390dcd097612e823e8c7f1b4431f91c4ac2f4a6c9364c4d8c423132b0acc2725f2308ab09c6f103d556c66cc95b09c6706fc7195611aaaa51d2b07c43322b94a8e95193429daf073476b44478866111c93654298d5250a2b06c63b0b75582e353939922f54d2e314834126955826409881aac0f13ac34595bd0ba24a84930865b10c61afab02c6b309a54a863458375254256f2b01c215240d567e227959eac030f8420b55ff8d522ec2afec5910c6a0f6441253538b224d4aafdc09d018957e690895f78c0e1a0a3e9c2c70d221f4a908c2d3242157d60c48518abe7) (ReplayFast.packedGroup 6 0x1b3434584eb27323282259c0cd0d520b1c259844f0df2328cb358ca089671a2c35482c70d9a12cc8f7887110d61fb44028855233611f443284e32ab245ec23b831306220ecc5a485f30ad2161c2c28de112b635825a4c5f308fa15a46f885891bca35944adc0f712b62264929495b866a5782432c6cd058e1a2c35484b32652033465044b38966138c34586a9058e1b3437c85a3a73232f2259c0cd0df2328a1cbc05500a212ca108c451089e326a066c5a3019a1a2c35482c70696084419a963310d6466cb4a96ab069a59ac5304211819a1c242aa86b30696168c36b84670da611c435482c712b60c7443285970c761854a0388710f2e20148f985c30b7a583411687e7072e0c2c0a184d70a1e021c0be823d05e60844350868290cb168c4ad831d019a1c242aa834b0dae11c43548615280e21c44358805233647cc2e596592cde26ca2d1c0cd0e121554359834b08e2168c432863b069a1bdc18e965903022d225afc26b26f12d2627586a9058e1b345a4826b23e21ea43d3926111fa2b249bc8c7696932d24b508b5e92bf5094a23495b8dee0332432c5a3019a1c242aa834b08e21bdc18e965903021aa443292c7169210cc6a3861316bd219635482c70d9a2d8c8f887a90f4e498447e8cb88b471bd406644538dee2f820ccc5d12d4905161ba85a2819b033437d81450c2e0334432868b0d5206644ad967109e2114a4adc2c7197a2b2c22ac3352cfd114e30b868b0d520b1c366966b0ba256f49508acf12de25ac41087c524c2115422981832336211c43183230d8217bc137826d06220dae37e91e6815f18c40574199838e051430b80cd10ca1a2c0cc8cbd066a58cc439886b0faa1f74409919b2d2a2d8463c8631085e02bca9b864883331aa4163966b265d0516384943b019a1aa41638c5b2cd6315a066c8650df20c740cc80cd2ca5033e04292fc819b1aa421b861709d659c41638acb12b6257c0c181ef0aea31e440d8819102e205431883d30faa1f74409880523121d5493c83ef0c9258ec19181d1019e03341b8836b0bb209b40a2918c83331a2c38488650d521be418e84eb0f1e4a540cc8b812ce22e7a0ccc68b0e121aa437c831d09d64a54238869d2956594c30b84371a8e06628d6d1d5018a0f9c90141998aae119c369896112ba32ec2cb933f073246b490882d505a6180c0cc919f2aaa49d41c48366aca752ac34587090df20c74275929518ad52ae34587090d521be418e84eb2d3e4a5629c83e10c4e1024b4348658d520b1cb29831d29561c2435484eb0d16219494a5425900a5092432c53907c2189c4328a3ead43184ca18c5d1288e50c4b52569face25a5ea23969f187d5a1e354886518f22e7c219830f26574cac2b64865a86e511c1b488652d0e1042b29d6532d41598e0408444a95752ac52256538d520b1ca55d66b147d4a565009671147d351e31785cb2d2d1c2638492950d1611c418b8d4729560c74b3185432d5a06941a59653157a07bc0c19006ad5b0d3494a5699a47a5a52b31c6f52529594e19a963310d6466cb55969514b9351e38492950d520b1c37a8a2f2cd628aa384c451252a1a2c23886a9058e1b3418b94ab0e12594c0c496630dea150c1a681a51a8e5a62b29d6530d524a5434584510e121bd41a68982a9571bdc94ad295295632b435482c72cd632a2b55c2c7260552ae37c92952d5632a23c7c68b0d520c3ca55878f0d855aae18e84eb252a1aa4b54c6130ba2511c431881318e25a9631884330c914a56b2996a5063a1aa4163868b0d9a5aa40c4952d102e21748f985d118f210cc94a56a989d611443459399147d5a9e9368a10ad4b1aa416386f9148a1b3463d95e5101a202c93088fd19795a8e2e88a3ead431be4522566383121144366963310e221acb318854a82b4be4a2b9414a6f318cc21980d12d4215b4116881b0b821f749bc56a181a215b4156877d10294b1e35485cb2c9e4b1c8f9569f900a10cca12569d8da21acc34184dd097e05ec3e68158aca71a2c35484510d9a0b1cb4e85e72ca55a76228969b90aa308ab4cc4510d162154405926d15555a5ea2c91f2ad2b0b1c4135693973e4e662c79399288d487e30b921eab5f18c421995ae8bbb1774b48c5fd22e90d6e1ad8382ad1f10cc32643998aae0e62b46c34901b95a2e2b486faad134e9c15b56878e165a16215856c8ffb05ac3fe550f886a1082382c0410e0a543ab36c69f0936127c1bf966cad0706ec7895627852e0a6c10f803b2c4e026c29553ff8d1a4ffa942c18925095a069df944706d2137c24d54478d12511a61dc433086e30ea5bec43716f9168e21b85a2a50b1b343458451250959d61e284a2acdb04e4046566986d2128ab2bc6890c3a1682b1fc3d925f5586e1388296aadb10b4ab6561589ca15b2ab6d56d2331578e35a91e2ab57117c27c84d509ae199c35a95a7a3c61282ad2c5cb10b156762a7954aaadb06bc2b855318cbe1462a79c1892aed52fe0c495a4a9571a2c1639674a85f39a483a81af20352c861968b20a3cf192c32491e70d7d503e0f5834927550aae15c82aaa8172b2c9b58ca0a36b09d48da536198b64cbead58c7aa56b0cf495a51ff85e653f426b47838d6a135a057c3d3085e47fc90f864907e209642e180b1015e50bc15f838b0f0652fc211439988ce1b4c35a967d0732134a5f0cbe1063a))))) (q (q (q (ReplayFast.packedGroup 6 0xcc457551998c5610428c9c61b280d460687f8eed054e438a6f8c26b2bcd37a6959926c9bcb1fac40b45ad8b5a12d26f0c69d0df53096309837507aa45e421b926296bf171442c4b5d8866501c4369192969f051c3d249eda5f207523a5d62d280d075634f81d519260d1c34f81d50e962d3c607826b179a309430a868513da5402548d21b233646024f6c335142d1d2e34f81d50696324a0eac1d50e96114a3aac3c104c217923a5c74b09d6309454889ed151e27ac0f7856f102e1c1c3aa49ed83aa1d2c4f68a9109d618ec33380cd06962c9c5ae8b5f17892f961f0852c95230d340ea47558c2a501a3a5c34703ab30943428c110e962f842758343068a2d845658a3f03de15bc40a87550efa2b2c5f084eb17d21aa42b78819102e31e440287070c720344361940703aa17ac9bf474b97d230446128685068a2b2c8f7887110d61fdc90d8a9118f249b49b5874a95231a146128c1123de21cc3bc87d515220c9c1a18b6118ae18846f08be50bf231e41e9842f26ea0fc26f0ca3f18ae4ad458c4be58cda30446128a910302315c5f28ca9103a27b41a1869f0cce324414a82f327ee030a648c7e70442549a619c32724720a5c10f920e952330441a28c252afe2c645489369147d2a466088be912c2257443887f7152232a413c854b28152f96abc91eb25992a46435921b24da31e24f6ca9113da30943428cbb185608cc5f44a9188a62a4406684eb184a1a146168be4952313ac6128685185a0d1c5484c31a5824b324f6c9ed17c230c437b8b60986330cc4f6845296bb2a3c0668a7c93db2d745b08c3113d930ce1a18c1093db30945f280cd068627b25aecc3116ba2f940668343152130c63428c2509d630b635286150b96517a615c6152bba515c36c4c258d3a1a7c6488cbd068e2f9c0668c2c98232fa40668c2e980f18c43198b4a966f279c06689d695ef30cc548cde113db49d46128b37152227b493a8c2515ee304430a940710ea1c2c27585750866301a4f6c1ef13d92bde6039275184a2bdc61889ed166e2a440f784330ae237c440b4c1d814206825fcd307288d2bde57b93a517f12bde6158c1d0a6e2cdc5489275184a27b40f783e9086e185c2b8881b0faa301c220922b07a618c48cc8de91bca2bdc41280ad04c6465293cc693252530ae6198b37152227b40c29279101e21d46158de0a4f3145c1ec8c06a4eb1bdc61945598ab24aa2928c4330c2a15b443686d8a44f11842978524a37b11848d4c54f24a14636936812b08a2489a59bcb3718653cce217903a966f1bdc59b4df18e0e30ae97c8c2a966f2cdc30a8de18dea30c259bcc250dea30c46038433166e1a1c36c8873102619242e88c2a9acb0f84b0e4b378c6630cc1a98b369ac300c401a81a89a8f1a2c30a92ea993f1f742144249849253a23a1c7430eda4f8a64cc09101a531de341811d0a3a06a2636c52f0b151d2e654943b194109ee06291d504f60ca20c8c02f010204ea00ec01d0e96064262ac4572459313ea8b8b63a4be4be25aac52f2b392d26b4c86da92b704143c4493587aa209237fc4590dfd219633f8c4e8feb1a44b19402d8372561a012c02d004900661d4801882a701cc0a947bb83624fca3c7c6d32cf91d5e367934a8e131a548de45f38c2a31522f3c61f26b1168e04185e48b2b18a48ba41458c3a05122c9c32d06622b7a259cf332161110e1e4844288fb1ac4b06447783de060c8f8875723510e5e405881110aa48fc2f9832086f30984179431d8c4659ca108c54d24a1061e3788fee824f0224b3140cd830e1b5c093844f0422033434584710dee0c7428284eb0e120de42a484770ab20e5cb19833510d621d48cd870b2d5615b42198aa4872f061c0668127089e1aa4163839688ef0f840c38127089e1134066868b0d520b1c2968181072e58cc19a92e0872f59ac51043798de245a20c3c2110de2049c22780cd08a2084437a8c9908e21e3c226831d0a0a13ac0c3854907c214b464f8181024e113c066878f063a13ac10886a9288e21748c491f106962d520c3c1870de214920c3c3e118da1104b0741278d161aa436682c7030e4ca436b8211019a11c43c7831d0a0a13ac2d185f30b22179c2c985951be21b642a4887110d621d41f487ed0fee20148cd870b08fa11ec23b91f30d860ecc2e1831306220de43dd87bd024e0e5c2598711147607d421d8574824f288449a81268b471a2c366969a830f061c06684710f1e0c7428284eb0b45061e35482110d9a0b1c34588530fea03343c7831d030e1bd499a8865069a2b22432c4eb0d161b349cc41878dea1b3427581868f1f1bdc108443981ea10e22d1c2110de237d2259c6b125de58320c3c68b2732327a093c335024e0c840c386fc8423168c22780cd09660c742758a270f1e2e44354821110ca3124b388ca090cb1bec41ec5390be3189c20445a38d161aa416386cd0be2215461185a28be312cc238831d09d6033428285f10b1e315c21b84411bc117c6259831d09d6033423885050df637c429c85f10b1e21944ad8ca90eef202441e45a389660c74275868b0d520b1c36685a309660c74275868b0d521b341638855103221943bb8b490ba2502462b4b49858e1a2c36686a910a612cc18e895b89d61a2c354885d0d860c3c16386cd2d261a74b239399147e4a14654486589660c7406686a9058e) (ReplayFast.packedGroup 6 0x2d343708a14814f11dc0ea85d10bde186c364810f0b1e1a7c16e87c3014e18c425283e10fc221cc43592611026466c9df95172d4a192c3248369008624a45a682b9057610ac1358b0b104a18ac50a83d707b6107420a8335059a4eac9758aaf1ddd1f864f68476894b1a7c0ea84770bde029c25285d10c3631043c0c7812d49129630d8435108a1c1c98e40a788ee07542e885ef0c361a7c05383e918c22d1493184370c665152053c10f08a617bc34f8c610f8607542e884770c36043c34f8685014e155462e84f110ba1c1ca088a02814f0f843e1866b0a5a07542e8847725f221cc9309517042a21ac8cd8181040a043c34f84a5014e53bc568969515c9029e31587e1014e0a5a3f0c34d0342044c17947c388ee07542e885ef0c36081434f8c0d0f025a945ff4781acee21120ebc1d70a311da691e926e840f163c103884308691c4e0c783d91be21ea4406943326a117be37b810e88ef043c37b869f0d3a318c34e869f021e11dc1a68ab088ef1a7434f82051826043c23b834b16a111de6458a1908ee2f3a2eac6a709ca5a82239c6a7071e18d4960445d986655fa1b5c90f1601075e408875b03ad08161a3810f840a1a7c50d869d192e043c19a8c15067a2c3413a8473188a18ac0ea9249052e0d6610a8c4e821f1a7c1028bd1040a1a7c0878c8503aa492434e8c9724de21cc9309517042a186c342859f10d6466c43888051026286c2398c450d9224bc495858f0cd21aa436085d506b230541a18b530ae61c4c9e98b0c86b3201435486c106260624163832110aa17bc137826d08b60d641b5410f83aa492434f869d040a325c937887324c2545c10a861b0d0a167c435919b10e220144098a1b08e63114364858f05ba19ac334851107c22f4435486c10d7e17541d8871316a60d0c60a82c72d562154559835923520ddc64687c30f8213c43b4845d107e043c41147138ae65a545868c151db21e022b9c6332c8113c635391b688e7075434f869d040a325c97c88730c36204c63284358c624a12165c0cd06662bb2164c1bb1d2109fe1e0839c840f1b34b2a4205a49207542c7869d05ba1a14103896f12d6184c13f927f195a0b2427784f1086a18c41ec925f101a498440988250b42192c324820504a20b2a21ac69d040e31ea164c2070d3a09fc92481d50d0a31ec656845124fe184c4b5896f0b1e0b7431883d924da0b24406880b0d8e498440988250fda167c2d0864b0c9208141b7837304a60b2e21a938a85932174404925e83e3184cb528433108e21343e288050e16167c2d086c70ae60dcc12981f103e6544a13fcde104fe1a741038bbd159e4924a1d8ca3089e45ec42d87e3266a2fb213fc1d50d3a4d84103c1d525f2081c35492fd10e6204c92481d50c360b2cb528be10c96192407c92612a2e094410386a90cb60b24342859f06e60104438880522f621ac90d87ed0d92163c16e836f08e61c4c3b4820524260f645ee943b17ad0816128827f040a086a239c93d2876250a165c2070d52196c9248871100a1fb4439881324c2075416e868506de23e430d864b0c9203e4a8b82510b3e0dcc02091ff0e2a1f8421e84eb05961b1a1b7c4f12bd21b1a165c61b0c96192407c951704a24a842cf42078592075430d92490d0a21cc930859f06de0dcca8b804110e22014409886b23fe1b242c782dd0d7e1b048f984f108e617549948207260e47f432480f90596491435f84f1247245ec364932f23ce50ec49e42cb8c3619242ea800b05964a86036879f25414cbe35f84f124361b248f38943a4da250a8f3c64901f201048f387130dfa1da41ed821b04fe484a922c43d12464912983d2fd019a18c4603834318154bf63188bc88593075492491ff05914bae0c18320a4eb1a94a2e4cb5a4722f8430d940710e621c493087ed100a545c8f982150cb632d423d4b638c362d8c2cf525fa4da32b2370c3d90c721b828ffd25f0e112ef697e81d524ea075497e962b03aa4bf497c868503aa492497e861b0f8a168410a8bbd25d6154c94a858f0d3e19ac33393070d7e137c8ff530790d6486c43988130d92196c3548bbf23522f245ee863107b2192c412851904fe0604576957f13ba06245d852eb83aa4bf430d924917c248e4a03887310e2204c40296a5288e1aa45e44bbda5d60d145de52fd8d3a4bf2975c69d25d64bf65f680cd068a30d2977c34316cd4bae0ea924924ea45ea924c5d103a9464e0668bdc986f03345e445018aa619ac333850102aa135a5decc19153303345eb4a73986a03345f642c988a61a7c62282c917fa03345df44538d3e114c539834d153129ce22981d5177a1bdc91c919310e2201453986a9288d29ce1a68a7288a730dc229869f186e1bdc6204c378d3e49241648bf1186e0d2c59f8bb508ee27d2924cbbd09d607548c988750e1615b4164843317de03345d94bbd85921a7434f8c4317f603345de42c98d3a0b241a38c5a85930d0c1a38b430d3e31140ea8685177e0b24487c5d10c660ae48fe42c98d52243c48982dd0ba218cc8fe966b25f20af415d82c910e621c49308805277e545ca238373249139b6adb8e6ca5c3137ca2352c18b8e50d295ac69d18114a862ea8314a52b56f492fd25f25994a162e895ac83eb07d40e145d58baa094ca8b5275acee2172931d31d186d48e62758be0a41f19ac333941ca3d7)) (q (ReplayFast.packedGroup 6 0x19a433f82f50b2e46c417b82fb0c0218243dd87b90226481405082b7136d1eee1a489b68f7319fc33482f7266226142cb86690cfe0bd48d887bb0b361da4112808b031e20d43dc85fb0cd229148e28a308f73165c334867f05ea46c43dd818f0c0218242fd8599070626dc5228a3f1462280415b86f928861ee451c94a5143520d6199899c8ed3165c334867f05ea46c430086090bf60d04110829b11220ca43b482b7013203ecb4647bb9a6e34641818d3a8ed32d9c59d8335136d1c362cb91b10c02182402b82b711ad0ba62cb82e9197e09fc5b2867f0cd21c346d583490ed21eec17b8865104f4cc43cd47bb8b2e2c6c65d859b045249a45d147698b2e180430485fb052e0a6c8d896888e1b165c1a1937515ed0ba613f859716ca0d0458d834315ee176c8db8dc90662290a156cdab1aae06eca8294871a0d09fe13f85970b360a8412282ad05d208cc6a9870d185e505461a470d9b0e360c304867f068a0ca43b4870d19960a140de899c8e1b361c6c2867f0b3619a438687bb05ee08a456f82811add1eeea43807102a11da633f86090652361c6c285fb05361c343b481bb1a064cc4a438d1d00ae22f40e68ce68ed319fc30483290cd2273c980889b290d1c3616e94c129f10ba6156827f0b2e166c15082450c1219fc2fd859912d232ec4b38af7197e1c341948a4325f221c43c88769052e0a6c448821501360884159803b17460464161833b05d21e6e69183031b0d1da62cb8b1b067a4dac6cb470d855a165c65f85971976182433f85fb0cd2313c97c821510e60a5c17a92611636179c5d142ad8b2e166c1508245068246dc2ed8d930466592c58d427f8b2e46dc13f876906822c6c2ed964a84ff46dc13582c7062e165c2cd82a1048a18dc119879b0f46364c6c2882f106a0d548c4870d1b06354c6c381c706460ab407a810d0f7602543ae87290e7e0354a5a838f04fe362a3b4c2c70b2e32ec65f93790ed2209a9bcc59726eb0cd4521536fa5e22672539ca73192d4dae15c91e6a6d3154c9985361a6c20ee41db8de2a6c34e346fd5359875a0eac6fd534b8b32526a159c61b0d1e0acc97c534987660ee46e7533f8b2e16641ce53358c1219fc2cd866928360ca2907d20f1ad94cbe0c9819724094ca60f0832885972bec1658b0ca60f2efc62280cd17f94bf69788b1d133a0cd457d52f1a5e230d419e89f0a5e30ccc1988a44a583550406052bd9aaa0a046ac52b5a8d20e0a6dfccd11b760fb46df52a1998e35541418d50a50b0a9c6a94ce19a3233840e68d32998b34d469c82831989498e1e68700a4bb17ec304829724ba369a6bfcda51afe0a0c66c525f86d2128292ec6690cfe0bd46dc8d811b920b841408adea493100c1c144c58b2e1664262839ea48b12448ec520fa96e354263fc59718fd47fe1728d7ca3ef03ec04645df810a020c2ef427f8b2e166413f51e78b2e57aa8ecc3c5053d46de2e885972a6d46a66bf859d1ba1456600893caa1930464a754ed9a992364a748c2e305ca43226f0c0cf196b0f24224428984ca0a2263fcb9f0b8e2e8a636cba5148a04ac64b4c618ba2324a620c5cb159930ce2e58a42985b2f84646492797c2249a609c45f242d2f3e9b786da978f188434385cb28aa4a7a5dec1a503421184018951496a3458c782841f22b12d3e233946c968b1a1c6164b0b8d66119c4f64b0180ee01cc286476f8c761ac43b74ae5839a427420f90a495a3107c7504529aa1a467c2944aaf8092553a4f6c05900ba13724b7caaf0a5e489c27c89ed12de1272557c52f2a9527b627c943b28f6472c63684d5010247624b7c4f9287e50ec233953901120eec8e5920f093d11b690286d3014e1a0c236944b00750f761ee85188a170174285496b8c521b9a3edc7db1bd645fa4a1d2312a4a0ab249ec2c7169d1e9606887a48b3f49742cf49298d96509c32f95e6921f1b2c2288699257923d622b957a91e318a4a21483f82563e02146c6170c660ae43bd828c8b3f1aac2cf47e3814e1b4c30383e72be51f8636995f70a591f0e05386d308ce155435995f92c391e0622892f08e27163cb1447018b2e1782370c3330c46099c3d5887503121b6c32b83208b7b17042de8361293d1a7e30a93548d3b029c3f382f48bdf0984112459f8c6a47da284c69902560bb2252c13f298a4dea23bc09b0075117636995c883ab075436d42fb814e0bea229d1d7083b17043aa85bc83e3029c16882fb08b9075691e8320821f051c28440638e6e1c04031812c814f075405385ef021e1a1420e410f814e17bc5f0810f03aa1a7416e868508a603345e3834d019a23c447a81f11501114e087869d08a60d1c5d744538d52029c2f7923917c2043c0ea861328620d1c95a441d8ba232d21edc6cd0e250f5e1b985d30b3d07c627585d103e10dae8fd96a4814f043c1a580a6859b063c9a482058cc61452053c4770bde0754102869f0d0a029c1668c610d0a1a7c0ea820508ee17bc05382cd17fe1a1434f81d5040a11dc2f780a7059a174430d810f06d64be4439881307ae192421b845286d70dac342869f0d3a075410284770bde029c16685d10c361b242c7862b0a864be4439926110264efc1b483d70c9210ac20883d1104a09ac5a2436b8d0a1a7c0ea820508ee17bc05382cd06d62d121ebc63316890b362e8861b0f02186c2c78c7f181a) (ReplayFast.packedGroup 6 0x158a4b4c06712d234cc65d8d670b32535c67f81b51ab132ee6998cc7036e356263fc59907864922635cded083e37725b1c68f16c531a62cc809b08164c449ed447780b2046423b496980ce25a458dd34b1acd272e1dd933e92d3019c4b493a91acd25a66af8d6312d2272c03386710cfa165c8f18d5d083e2c6c23b811909b2346c2558c6918d62d945d1c5c71ad92d9633e85990cd20f1c95a952a963725a44feccff198e06fc6ac496992d2019a4e5cd5f1ac6016402e88911a36496c6ae496982262394474c4951acd239614f8089027922fe1208d90912319c433e805900ba1362440c10d0295214e02b933a904f0e8c1e747b9880e15223cec17d07921432033c5970bb637540338dcf0d7a36b2033d4c700ce3742399c597195d1c6e08892048b93165c4fe43d7ab6a0302033c0671a16551c69f8dbb0362356a1cfc48d0a85087620391e0829b015c2e4410b8792542a033c10b00ce356c0dd8dba821736b412b8d9a80cf019c6e68dad02de042c692810507ae04b4474810500a237346d6816f007e165c2cc87330e721cfc91183a50f660ea46e5839f094e053418182b11b11042e0338dcd1b5a05bc092803f0cfe165c334871b0f3a1ce4474810b19da013c38887670f7235dc17c82e5025a005c10e89cb29e2224223bc59b0b32011423b47b980ce3734474803f0e3636b40b7810b19da013c388871f0f3a1ce402c859b0b3201246cd882705ba04b40818011020e00ec69f809b19a602d413e85ef0f71209e6cd94a90f73191c6ea410b8f3a1ce402c8dad02de1ee46bb8049219234fc083810b02591ee63ce87391b36019c6e688e90e3601646d6816f007e0b949f7812d1a7e002c00b90c90e2201143b38cd30506086a3cec0671b9a23a401f80671b9a1c6c6d6816f2446014c6c48dad0f3a0bf46bb82e511011e76092867f0b2e19a48d882f88e370e941da83a90f72373a084c17b09821432033c0671a7e041c6d6810902de00fc2cc83d7025a1ce439a875f1ab6366c07a81f7038e07240e58dd31a4a33b49dc80fd01ba372c017805502b2493c911948326b1163604980f101690f5e0858dac80cf356c03380e91635019e6d6810900ce042e1718dba8213165c123825b23663752033cdad02de04240fb81c703fe042c390878707ae049433f866905f235dc6d6816f1b361634033955319a5019e01f8283016a4f0c45f801300ce1c422c6c6090bf625a414c43d78b36366c1eb822905fa09f493d8d89057e0a8415392c319d90f5e092867f0cd20bda085cdad02de1cdc096813309d604146e793d71a4904266d68cc10b1a1d841eb8d7702160b74084410b9b5a366c12b816f007e165c2cd85992952089c6ea808b27aa2392084cdad0b1a33046cd82570ec21e743af873502de00fc0968133062a002c082810b02121aa434587151a4a214c277882710ba1afa1ebc7610f3a1d7c3b3873502de00fc12982e521de04b418a800b002e042c08486a90d161c5410d821d0e36187c41083d69637374c8d18cec92d343546e8496783ba4ae2474c0f91b3523961ce8dca91af014c12787109123171c6ea4827874a4d241d687b9898a372a3cdcdb91b020b846e4476981d203d4674470d8e1a07240e58cde86b3192c8fd86dc84ff165c2ed859704fe2fac5f485c70ed22fb41ac925c8ed309fc33f85fb0b2e166c33483410df22bb48db85db17c6497437387691b92369c6b6822505ee0a14045950b19ba53d4a6f42fb85f6239a386cd1b039e338a2e4c0470b361664050811300750c36af895a313090ba60d68bce8563165c2cd825f048109fe13f82e90e1a0ac41a087690cfe165c2cd85990cd20bd443285ef044a22446c342b19b560ac4187830d06862c8a186c67f0c120ca46d5879b0b2e19a417d82f505ee4cbc8d88826856336ac3cd86710c0219f4304867f0b2e19a41868d2305620bec17a82f723624cc408881c703b2078c0f392051a7a1f846ac8ceb011e05cc07482b701a62cec5ab872903121d740fb42b185622c8c1a48d970b9203ac0788ceb274e33422e4cdab05620c346918d9704ae2e945cf861b0d1e2dec2e487872c3e0afa2e4cdab1646365c12b8349266234240b788e911ca1cdc2e487151b920e9406687010262021c08187b88b9323945cf85c90e290c361588dab0cfe165c2cd86690606361c12091b104be0bd463f8dc8856336ac2cb859b05ba0c3446b8d870482091415891b1010e097c6758d731b92259c6918969239634f24b4c1cf0b8a0d24565496782221ee246bcdab061a0b742cd83031a46235c3dc808702f2089c68048d785ba36ac2cb859b0b32044468094a9044e22466e4808b0b4e0e746de47b982b2071c0ec81e31a7a356467580e91c1e1ca43ae81f7027633f23cdc05900b61e6a386c70d04fe1da43dc8343106b1eec5d28b7b066a273a3ddc7bb06760cb461a47bb948a0cbc4f847b996ce2c8c19d89b68ed3165c2cd83410452176c8db925c8e1b09fc33f866905ea1c34334867f05ea166c3b485ef0f7220d419a833115aa2c741a486f914a62c548f387ba906b166c334867f05ea0894041808b0bde0bec304883515aa2cec19e8329265e4cd45b38a670df24e945ad844b03de536a41ac6690cfe0bd42cd85ef06860d2457d8a9525e21be461491b70f7707bc6b647b98f7227c41a189b68f73))) (q (q (ReplayFast.packedGroup 6 0x4d84096808f00ce1254238934b01921af46f180f7022d0a7e083878883f300fc35e8d0e825b019c047809300d2013c35e8cd70b9e33ca08bc08f0192019c38887350d7a343c66b93ed18d2351206cc067011e024c0348599070e102c6808cd68127024c05ac25904b63652049c2470b2e166c6dc824d0482364a034c093019203bc4a58067011e4d2c9b080b501b201a4238849527f2345a034c0c901de00f403393b100d2377a06cc0c900ce06e40d78d17022e353a05ac08f0192019c05a80d9037206bc6838d3b022f125408988e481b3019c047934b016a024c06480ef007a252c9b080d900d236ba05ac0c901de00f44a58067011e166405a86bd1a1e125414f8387276202241f48dd9277a4f546a28721035e340a05ac0930192252c033808f26964d840dc80d90d7a02d46ec40d98b320eec9d883830a7628d2049c0c91296019c047934b26c2165ca6694df0126532c06c8db304b602d46ec919d2762133c23893f11a5102d612d80c9037203bc01e80670b3601549ea87110e421cd40968471279604cc877801105ba35f408b80b4825b00f438887350b36166414f838701160fa405b900d002209f4096822523fd03660648067011e4d2ca6f856b0d7a36c2049c0c901de00f44a58067011e4d2c2cc8495053e0e1c9d8808907d24ef46a18093035e02dc39080d927aa37642b58dd681b3255c12d9496811f023c0648d0903f23362047d4f101920ac40ba859900ce33b41e1838307d219f4334829f093e07e42cb859b19120ee4120824719b2369404794af233a2e8ca598ce5029a321a047c0c903f233b42cc806707860e0c1588669077233642cb91b10f62166c1208247010e0914644817507d219f414f849f0096044412e8159011e036405b8c990e390ee60fc8cd929aa03240fc8c89056205d42cc806719da0f0c1c183e90cfa19a414f849f0096165c2cd803d077252bc8ce8ba316361c44806871f04fa02dc05c808f0126235c9028137022608a466248d780ae33d21dcc0c901de00f40ba80670096097404780b70e3e37fc6c883b911ad1c7638e925499cb00f4806871504fa0a0c39091d72ac234d264cc59700aa013c8f18cee990f00f438a900d0e4209f414180b923ae33924e5c25904ae36e238ec0670b2e478c5d142b18b32019c67683c307060fa433e8669053e127c0fc80c919ae03bc681871d0e52272c6d18d0b19e603bc1588d8f054e32640e381cd190d342e6768067078619f4334829f093e16641c183e903f2335c06480ef1a061c7c3af814d1a8a342c4a591dd0191342e0e381c9190f4cc469449cb8cfa19a40338ced07860a7c24f859907060fa40fc8cd7019203bc681871f139600f46fd8c871746363c4a588d69a0702dc05c809319e605346a24c8799da07e466b89cb174637ec6ec8055019203bc01e859900ce0f0c1c183e90cfa19a414f849f0096016c6858cf301fa05346a28da30126096405b8c870e4251ec681966c9a1703bc01e85970b3602e439082411a07091c4a593d49397272c0334ced9be603246f380670b3217ec0fc8607082e0e0c1d2838708e252b40ba8ced09ee20043b08d0319b234260de8dc29a0703dc0ff4ced8192019c2cc85fb03f2181c20b838307760f1c0448ced1bfd340635e8cce99db33b468294c699db376c25384ab1bfa546c695495784b636c20fcc0c900ce31fc0fc878581ee379a0fcd4f11bfe531c0fc878501911ff66a481ad1a211e16688871b8376370a0fcd4f100ce31fc0fc814d08ee521c02e88910e3633ec39d810912291c6e2cb85d10b96255a12ec0590e3507e60338c7f29e24d8406494ad0096165c2cd8599129633b43c294c700b204446a7803b013233ec3fe81f90542369c12e8ed899db0324675cd490362370a3c2d4e3298e032403385971a621e1492b84a7233915f6a78857c99d30ed421e924709ed334e0e584d0991303d40778ccc990f2d94388871f016e33625d1d3591bb20ee46ef4b6582ea059c6944b1b80aa014c6c5496999a6376a4a5c17511d305cc6d947b1808200f466441f9809e0324033859703961ff40fc82a10eba1d8c39491e30f62488c0208d7b09a235e23d8c247242a1ec23fec1cb2bb63f123d0cc890b8e321a3c2cd4f1bde34c4ad9873b9bf653fc6ef47378b2e1744629457da97a37fa12fc5d11295092608687fc8193019c58d80670192338c3c28737078e1c046ab8d5504ae357c07c8cff02de00fc2cc952b08e20f1c1c180570096181c2fd859b04be09846a98d512916014c1248d632752105c04c803b020604c439c873b24461e848508303098a346a124c0531aaa03e467f803f09be0ed45b2857d04911e162cc873711d254aa39bcb1b29b5173e20595508afb166c13e85ef25410326033896901922e8a1d5c6132b51076e1258285054e1e12084cdef083e377a064c59723c6012c338867d0b32357420f8d5f1ad60f0c9a58c7f053e0e0c66383e9007a039c05c87210e6e04249228d630756032468d84d90956471c51182470b9e1c046b640c981920164088928703b64cc2084c4710cfa19a467f849f003615f40848d1a99cf28342e38a0a92b705944ad4cdf875643e25d1c96900ce359c2cc8a0b1746170c1e3922f16c6283a5d1c597141a2e8c5054cd39be612ac6954ccb8cfa1664334838707060f1424f4cc18de2) (ReplayFast.packedGroup 6 0x23044a389411862163c6f888fe847f2284024891f0d26185436c8871100a08fc9ff88ec803f069c4508049053a007c48f88cd0d26188431986f7122e10dc94f88731026192411fc5d11235007e0d3823f053a007c21786310092234c31088a1004601f49a08873102619242e18c88847f0a7400f842f0c622344024829d178e234a00fc01f085e0ae4312826500f218e41e9807f07d211146d08d9d22fe2114326401fab320124461861711421b2434986d9085e185c31c83d300f201fc1f48445034e007c14e80df004601f4439886b0fba204c32686490b860a942118cf1071658f423e82a3047e3b3a152c42f0c2e0a74011807d054a0a9cb1e823d1b190bee3068414834f22840d3804912da1a4c14e88d50c6647f414e88d505720bea450c29d1192012447188e700f2007c03f86f70d0e237c64c80db1142112446c843301a24a4c4708eff11ba155446d4c99869a239a470c8e70dee237c02488e30c2a1a9c272943111c1322611e95a0840f184c10345cf8ba2173a4aec697268d012637a80488513174414448c5825613ac7c0404992ba174414e88d500fa01fc2f2804711ce012417dd59911890ac615882fa8093012415c8219217905160a291ed24d907e60fc8ef2990f1b2ca944c7f85c63d1a023c04700920bca634c51f03510ac617082b098630114024827522ed2f96095959e97471a4431092b322f12d7679d8f7d0ad63e0a4adc05112b52c6e8c58873146b49844f2c5d10bcd2556230852f0a9e14924a7c051255d244634d927691ef42fc7ab82e72229173e2e58954853b173c1a5829d122223dc023804500961bec29d849d0b12104a47bc07b008e0114025807f0d3614fc24e84a30826117c9e6429d869601f403f85e5034e0a74023804911ee0c3c86182fb9ebe0b9c88e429d80fa01fc4f285e5146a173c1a5895d0d12185c1f481a700f2011417d886324c2204cb2b86f9129e112c14e84371cf62314141864e946b0d2c51a49e593ca173c1a5896d0d0e069c94f8871100a0bec51ac6a911ed0bee47380a7008e012c35f84df09421a0417d4a15a5c212824f2c34b12da1a1c0d3929f10e220144f241a780f601e403e807f0ba2069a4f2c34b27fe23da4abc58f24991fee22b87fb26310dae1b586d89297139435386c2925b1a1c928490789ca4942472c457284d0b3691d85f50599235e31092ba90a7073c7d747b1a0920b9c83a47858c2a2d723b4cf392bda401a39bc337031252ea2e7c3430696173a395ce191e5e06bc78f472382e63d6238fc6b3273d1c7634394608e370e6c96d45cf91ee24b4066890686b730c48bd429d84e218a414e406187760d6a02fc05f001e0034005800900c20b9c0df806328710ef607e83bd2a220e7215fc2a7057d13169be80a72a7d0ee65f08a14833306644f842b185ca3db20ccc29f13d206644f382b113c6111c4f042b1814e26ec34d89eb13de4be44388805290a27420ccc29f13d21a14158869b13d627bc30d85d1077206644f043b9908e2114402870709e24a7c4f289df070f155495442b193c6278414f923913d21a1492886f513dd0a7e37b89f0846b15245f2854283f3451420f9140829302e40338149022e338c0758d54829304b403380b9005e08e46b3412d80ce357c07c8d54822f01142cd859910a50326338867d0192136205cc0b901e2019c6aa40c9877a52ba05cc067198d02d62cb85990a0d024e1ab839080d308d40a4406781ea03dc3b48c891b3e026411c8da48037019c064801b053e322200dc06700d24ea406491d908e2491466583e903f2045c66c80931a92006c69593631bf9006e0338069275253c46ff80b5022e33640fc91d908e203249f883ad003502d603380692752369405a83868037045c0fc806700d24ea49228ccb07d2476423880c90036024c66d949d19a9006e064806700d249149d4811729260ee43a085fb1996181c20b81f907d247642388597056204b4082801b039a1ce4a5a8723094e02e48ce8cd4825b019c03483c5025a37742628d2e825b527469393631a81045e033806923b211c40fc80c918fe04b423b871b27da1ce408b83b90e564ea41e284c51bb601540bd805902da00fc0258de70752334c9118cf5048e47da096c06718fe03240fc816d007e01a49d4812d0e72379c6d28d2b00a237f4a4e8ddb0752488c12b8db4825b07e4033806923b211c49d48d2b025a006a1dcc06700d2476423881f901921cd49f693a9248a332c1f483b90036173c38d84771a551c6e0338069275235222e7c06700d24ea466c43b98e3e1cd48ac80b6870f091c0338069078a095c3808db8856301a40338597070e478c1588d40870f33bca4e8cf88563165c8f191a31bb9024e07793ed26ce024a14fcc7f00d24ea43c280c883f3019c034924527523442096c06700d24ea438d80c8822f019c03493a9248a1ff40644069a9e201a206cc5cb0e6d024e0d79560811f06b414f406980ce023c9a59361019216644a5809300d203646fd8def19ba537c07b94d70816345c1c38383007e11c41dd8ddf00aa1c5c388873b0e6a11dc9f68d4e81b3019c047809300d203244a5934b26c2166406c8471092a045c6d98db1199e341c2b580f7081600fc1c183bb1b5e015438b871109561cd469093ed08ee34ea08bc067011e4d2c06c849503f2024c03480c91296)) (q (ReplayFast.packedGroup 6 0x2cc13282b90ef60a2a0f8c6f5021e1be43a18c2d2c0e28fc0f88345038107c608786f90e861bd46168437247207c456f856d10361f549158b8683e3043c37c87430dea30b4b03843724720d141a18947042a07c405983eb103615d40f78aca87d7185c3ea877910260fc42f683eb16c107c66a98c2c838309d46a2810f0df21d0c37a8c2d126a07bc0f88b9f192655fc21b9239030215d44a09195102e0494056874f038107c637286f90e861bd4616810f0c3a356c5c6893118c2251c0f88437042a18b4a0c96569ab71be43a186f5185a581c0874d458df21d0c37a8c2d021e35146a993d1171a581c5cf4d53961a581c58c4d458df21d0c37a8c2d021e24d40f783e904fa02cc72994e523aa335249acacb2c0e2aca3a1c10f07d21bd423086f911e214dca2185fd0c2214ac0cd91d50e86273c5cc8adf14de02cc0f78e528e871bd413f834305a21cf43518941034e4cc410a91d70e86267451f89b70ba218cc15c956f2cad1d0e3a18cb316b62c545f182b911c602cc72f83031c511d0e3a181ef14ce294c05982b91ccd1d0e83d8fad1ca6417c18180b315d9043e37a827f0e86043c23086f911e24e94a218c5115fe2e04308834506861cf462b91d714022a8c5a186a3177e25040f7863305721a242e8940d2662414c1818fa0821f1bd46a28b81188a029c1a2834305a228045518b43177e1be462881ef258e1aa462c878f021e31223a1c6f5126a1d0c6a2c6f5107a1be45cc8b8d173e184c2e8923900d22e1a49ac6f5274a1d0e4a38b808523189c314829123c21b9489742918dca39ca031c08926090036b3a849e8017079c9984009801e003400580090372018ca1c412981fe0a4404e81288e4f0f54ab6851680d318c421989348027558c1f687268023092c3a1872d01a600440098068897b12f42ae4d43858e06241914d4182ee544a69fc3d528ca4a7a69dc12505ed34de34d84a0926b15b4b04864887bf1b2c49a436787be0d9a69ac13b006a088a697c0c5018e00bc9ae4d29807a0104021803f1e8a384c2058f40889f237434c844e92c71a4c4b1444f889e572a4b2c62112c9349e1e180ff0889349604d81a09a43049c2c5407d810201f24b2c03d00860fca4b1c041007e0cbcb2442b38566258c37a896492a7198c19042b38082010c15989529a334c7491a931e87f700e410583fb070509761218245011600e41ce401f803e09723e1c01f0f8511b600f846c8fc7007c3f1450b803e142a5dec01f177914a600f85289a1f007cb364d0b803e589a684c01f2c210e6600f839884f3007c13c4d07803e467a681c01f2a290b3e00f82ce9a03007cb0c4cf5803e5742678c01f242121e600f88788e93007c3a44cef803e461a676c01f2825339600f92f499bf007c9444cdb803e4e1a234c01f08d10d9600f836499ab007c8b84cd3803e482a26dc01f09b5333e00f920490c3007c4304ccb803e46fa01dc01f0075023600f808c998f1b5436981a4998b0a141408e5a960f2bbc5838335131d326614d827704ea0682475c67d2cd2006a42dd3ff11d6216a644c6d12c4530c61c9951e985719f433986790cd6596a031c03f00c510e630b8438980b06ecadd47818d961e0215fc0eb057d1cde34b8736898b05f42624b0b80aa337a4b7c54b12dd10d6309843488e71a242394ad18d9637c24b6c6912c2d25763488de88407014c101491b8d5e246a2dec6030b7925663459332929b1a1c6154093874e024a4a3c2d1034d017e143805e8e3f155438f43dd88b20f724a0c0a726011cf6053873c85ef029c17b46a1814e1a82493c55516150fae2fa83ea923f019c8e747059b3245ba101c2030e09246e22b9220922f1b2c99e47938d1a1e4a486c0a72a3123fe318950e91e71a24a1b48ed8d96579a475c68d2851239e346935691c71a24a0b47bf8da6541a05bc6172ba9011612b9478802b0fb43df8721016e002400a804491c30cf419c89ce863f0cd418f48df866a5aaa3fcc7dd0ff1237634c937691b7072c75048cf80e6017402c80770cce19ac34d9660917b249445e88cf12a1236602e805700b23a4c20f8fa691ab2b447f1478b84961e2c15f48d38cce19ac26c48d187da4252467c05700b210cc7f48efd00ba2b92466c17502e61b0a464c4ab0241230e7f2841f1fd51f267828ff3039a42c2397c05d00ae429c762841f213d1c268bc942d0e110be605382f88b1b0a140db858c872307240a540d58e5e1f2406a801507210c560b782e506290dee1ab83a706f5230604d851b0345228636a82d128d520561c7939c8b9f51c4aa8447f875e0edc8a144798d4e1394a2343078c62204c3ee842f25d90bd640287970d520c3c9ff83070b86564a152c46523750a8e21b928f24362054b0a429d85860c3c4ae423f806600dc0d441a7814e0bd203fc5af0bb501f604d9571276d01ee0b5814a80f310dc602404b88fe195423c40499d7641541539064808f1a449599534808b010c1f683af2595007e023801e80473b1c1539062803f069c022801f0b860a74011807d1912173a022c0490c2618544ac401f847e069c37b801f1142011448696a5108e20149ff88ea808b2284346823f00f201fc0d386f708920124022804b082601ec4a696a5108e20149ff88f280f718c414e807b00f201f403f86c90db247f443988132d4a233c49382b90a6a) (q (ReplayFast.packedGroup 6 0x6e484547d7a2523dac23a91368f2b0a1c3c9c59d05191e0621989be80f301e45fb843317dd1df686282831cdd1d6e1418e708c9b0cc432647598086010401e8e588e870e9c3c54737aa8255140d447199f360734759464d84ce1894643461f97620b0c5bd42af855e4a04307461d82561cda2e2c18925f614542fa8952851b0a3458c45a98d3246322b7c2d3044912a63c0880a87bb084c307428d8dea2c5c343834715ea47bc435919b069a293c57488df13310a262338c8884ff0f943f142198ae221b436f41d38d06126c1b4801a83a31a9c418880526a616a425486be83830cdc57d410f83a607041a181d1021e1bd45ee8b2917a21be49d28be3177e171430b863305a20a8c5eb88a117d6172c32488470ef62fa20e9c471068a074408786f50df21d0a0e0c1d103821bd45b741d18df20d140e086f503a608645c0834305a2074420493d10c221e4a0e8c6f503a6086455181c117020d0c5a1875918a2043c2a082d104fe28040c281ef03a2145c28a85e9089a195422b873d18921ad462c964f0b9620bc0d3881f042a168462b41d1901a2044419875b2c9e074462c81471142312210cc21903a6043c2a086f5021e1d64146834307ba0a2413a957f1282465409b937287bb185c168834319662d6c2e886330ef6211c30f864885130f5421b877d0512294c361899c851310dc30b863305720994326884510120a22146c1c10dea15bc53742198eb20f540e981c1021e1bd410c8b99173e0f7421b82a30d521a2430e85d10d3650ac5c8836908be126c26f895e84331d6437a840927a217fc30882d106860f54365871905a20ca40c0834307aa10dc10c828d0efb299c361944e8eb3074c0e0810f0dea312c6528b9506860b4430b8b570efa4f44654875916211df608786f503822e541a18b570c2e10dc1688abf0d9e1b943be8605065225040898a31034607bc04d85e716220ae40598e468efb0b441a18abf04fe1df430683291b32250408981a28efb2d5c319827f239a2c4415c864d10861df41558c708f27315c5a18aff0eb317443bd88470ae51c666598b5b162a17442c7863304ca1dec38c456f821e1bd40e08b9517320f542b789ce8e9f0f542b7c4370d850f765ca8b99171a2e7c6128b8083a74e9437a8c2d03a62acc91c86a915965a8455641d38e9e0d0c9d286f5185a07041ee818503de074c3bc85f117190f763548a3f143648e4b508a1083a71aa49d286f5185a0fa40e0818503de1de45c68c93125e31844958b5305a21a7430986330ade13d4279877b0eb2202c42381d307ba15cc32580cb054e2c3415d8275232a4b2c20590588ef71a243e285a1042a069a2b7cbf90add1de691c92a28e9f4e9437a8c2d021e321435492392d5232a23a1cc2d17ba2a0c5e889dd08a248e495246c3830a07bc40385168c9f187c6288433187d187e21b842f18e9179e13a91948b8b2efc21b8be28a673dac17290ca88f728e421b8a0087d70c3c35486c2851f06fc724423b8c2e10dc327421987aa26741a1834515aa294c0c28517101a1f7498f8b0883830b7437a81c104ea08645f4830f0476315c37c920719660d0c17e8b61086e110486c90f1232a0a9caa88ee084771bd410c868d021e32a49d286f9192648e451f918d18f108660e0823b240e085437a89dd0d2e184c2e885a110521f143f8884704322f4437c93a517c60d0c5df8b29086e18cc32442198dea043c5ee869708a204ac10c423b8382580c299421988f61be491c41c1821e1bd41478219195228c419b81c084330a3c1f582c304320c3c35486f5147e0cdc11d8a3f192636a4487423b8dea1be49d28cb318ae10dc11d834316c1086614782190a660fae37a8be907d60a3c37a861f0df22f445f193a5177e27741ea80b30ba210dc2f385758fae0fc21f5c6f50df21a6491c89dd231a2f22147c6f5051e0a7637c8b14851f1bd457686f516321bd4a428863102656bc584428d8c321b2c13286330572193442288092a6245fa144c3d50d9610dc3269265108a197c8bf41c18ba2179c4158795053a2f72087c10f0dea070437c828d08c223c49d294430bfa184429591d506860a3c1448b19162a2bfc5768ad50ba210dca42863328b10a26b328288851f0a3c4ce428d8df2070408782dd0dea30b41468275068a12941a19207232a085417e94d307d628fc4ee8533861e1aa447143eb87d604ac7468f391ea23d340f782a714cd0fae5e88ab316a60c3c0f78048851b043c37a828d1436324c58683370f260c3c5e8428d8df21bd461681c1021e0fac1a1828c87d730b416e899d118e04ac66a819b298a294c0f78f38851b0b74146918f298a599c147ca3f289e187ca9e428d85120a34b038a3e851b04ac19b80b31ed234bc73942899402315c5a183370511070629985370dea070429c810f17a20c3c1a28ab3143632340f78c45086e110483b423b84ca0a320e0c5390dea070462b81c10a662f8491c810f04761aa41878699086e4caa11dc6f517d1070629c86f50382280429996071471070629c86f50a6607046288bbf0d5248e4b4b41c1821e04ac29c85370a660b7437a81c104ea0d142528c2d126a07bc616843708823cd20f8c5c5283208ea0e0c10f051e1bd42998b150a6e354a087c743021e1bd437c8c2d086e185c0f88b8d068a0d0c5a98947143618cc0e08215161a) (ReplayFast.packedGroup 6 0x6ec7c342c99a8a0b246d24de9a0ce191c8424ddd8bfa4c6a6ecc5f92c6d00b66ec802d1e713766ac681bd0376387a016c02d1ca535f68468f3d037e395a629c5d10b96314a362d0a50d8a40e20b2cd7d02c9207e40f8437086627ca1d0c3bf07411c6eac8871a8907120c209413382f604ca6eac17d256d1b1e50a8ac721651b160d68f7a882f18ac20b46518d8a19443634ba1837238325b6c6130d1250f4a234b6b96da2da438e8b6a973b0d2c070406b852601aa3a1c7431d112e6e2e585d117352e3e00386471ba90eb61d983ad227d1e6e61d879b06bd2d7e5ce8b8517422d7c5c747b18f623ca479682e11e5d23de6ec88f71eca0b948624dcf9b9e3cd23c4c16f0f11376647b82e305c23d0a63fcc7f2185375615890cc9ba71854a2a932c9973172c2e88cb89ba317441464dcfa0ee0b94826408f82da023a6e6c05500a6013c7664db3807e010c01e8e1a9b37089c9e38d9a986316246184d6f9ade36ca5bec5d708fe45441d391468f2701543c9416582ca3c2c0b48f2c953b2a5c54e435f86be10cc5be4dcb9a8a3c226e1c247048609326decd950bb243d46c9cd951b2536ee2cb85db29b535be07a8d6e9b6735bc07c80f11c9d36c6019958e9b5f191c8534d79a08a07247fb4d5390a635e46a98d718c8e368a691d3251a45333600d8295199a365c6d387951ae136b69928fd89b07360c8384afd8d0e4b8a563c5d10b962b1a23fc3a908fd2b6633488ea9053443c8a88f7f207a42a407a8d9500aa0594047459d95922d145634203a1223b047d4907720064214854904d2136416c04a810d05c216741ab82028fe300fc0218f708c8b191403c882905721fc457e935515b12a7e03c8829152e2a7c54e8207155136ae12b824b20a936966a28ef09aa7351475a40fb81f602646a993a69b4740ec0e48fea9b433e843238fb09b1301446c44ac1808603dc5604d8b80a2362a6bbc0f51aed363e6c78f349abb35746bb4d7d82da35f26c1cd831f99367e12882572091357607c8d5c81af028406b4d9584b2094412b8d95218536766ce9107074e44226cec3b3075a44126c9cd951b25366e2cd86829b2b0bf41264d9384a6096c85e4ac1875e494a54fca9f086e2b026c7cf2b0c8e3cf26c6d0650c8e41fa6c5c05500a63ee26c4c053009e3a523d8c7b105c60b948254d87809e3a821bbc377069a534a657c34b0fce0bca391c9530e4530ee61d8cae80270ebc009416582de05b40b28fa29af31bc46bc4d6f9ade03bc07b8e629adf391c079906a81cf35bc75c80e71c8d36166c28d891b0d2a5e21b8433152d362607980ed1c09361e72780e71d81361607780f701d2382a6c1c1cd1dbd35f60b981671e1935ee02b80fb011935e642989309aef4e549c88eda9877174461d4d6f81de03a470343cd879a14321acc6150d0e0d626afd26f0d1e4e5a5a0cf351e2207347444b3d9e1a3cb40e68e8290532cf44148b409abb03ac760495b8bc61dbc046415d839a3e5a099c6d102ba1bac3e6400982da04cc39c803f01ea256c9118fd91c5a0a140044d5ba2ca15ac8b54793809e3a72141c2830f25128e07580f11c090d8e972839b06c6128a6a9c35301bd35160e68ff6998b073478a4c9f82f60572643c1d924311f069f29495079212821bbc34b0df5003e0b693ed011e1ce400787c106ed31e602192ca8e6315a436886cf0df513462fd86070829024e20f84d10e62024a630c1d92661316672881b72009309672a9009036e422a177c0a705de1a0a5fcc053009e3ada126c24d17f2096412590dc97f30934869824f21e90936126825b04ae435a0fbc1f72496034a5d9c1852941212e39581bd10952dbe37c8540968f0d14a6c4b4388662eca58ccebd1ffe073c7d24b17836a06dc708472ba4d61caa008c2a70021214e50a885303923a8a50ad00910a63b123a1cf751ee21d0c7a54975a05640443a1902e802b0ebc00a447b819a280a0f8c1f10dea27720f8c6f912ea1b9431486750bf2114c3138611104a033417786f50d0219b450d847b147e290c25186890c5e0da40f84975904a033435482ef042a19b437386f90dea286c29f9443140211ec51883d5147e185c340866d0d121744b2b942b24c20da44318a14904b0b44412888793de1bd44f8482585a227c416982d505a21a0437b89e913c21bc4443834d069625d44d186150d0e1b64949925110e6279c27587dd1a06278c98f853513bd1e66119838f0f3118e631182650d920f6431c8b17104a2034439922d0caa4ce258bc65f0ca6518a582c23312992bd6219863107b2108491a91ee95d3334c20a436b8c2a0daa56ac5d514552aee30a871c949f4e9437d47578b9649d231ec63d0ead13ee22f84fb094128a608993728f33034431c923112861e642fa8c9e8417082c1114999876a48e4124495f8cda1a0424d495382e205d40bb8f2c926b00fca7348538396214a498cea71ff607347c74831806220c20a1c14324e207240e68eb092570c3454a490f858a0b1c5b7400d811204ec00647f1886e1fc2463c86d12fa2aec546486d90da27a40c28c1a90db060c0c78a28906300bc16d475383de4d140c28753102101160b98044905f0d340d2482b841a08a23beccc50ef91a660df81bd1e751a5634a8699173d20a62178b46903f59ec4fc4807858e099c42847f1885e2c123f1ce751ed6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ac14d43779aee35720aec3770922072c0ae44919d5e072474f4489808601048674485836206b47b644839262120c0e581c91d2d120e75c81cf1f410dde7d48ec1039e400a00bc0170ed1050e1bb814311b649c2239d04303923fca1e6ceed03623ac21cdd0ff06c71cac83740df86c6037c70a81bd1e9d0d8e8338e47037e3caa17dd50d241109560b4801081bf06e40dd8e60813b17fc17d40098b3a002406f809d0de209548ea809b02264aa40d183510351095604e817d04aa4b7437b850c84ab02740be86f12a9a002406f93b3091a0d8c2ed8e0a813b1bdc04e415b85a209ea04ec0df00120e4c06080330062556c1a593a30012037c37883930182031c1b183cd081e00bc1cd815b02a24ecc36884df27d2095423986ef013a33f4a6d439b81be00241c986f1018200bc0a893b307350f3606f800907260d8c37880c10066556c017815102624ecc9ad847d0736056c705439b993e07aa115c62f0c62283206fc0df04561614098848d07350d8e2c493ac84570f3411586eb06c508ae248822a86c70f3437892a9069a037c05380090da2137c989802d090a16242818413090619141b182d1217211cca6181a50abd121605386d1072604c465a856f09050f36378848502fa1bdc28692dd00ee0f341c9834d0eca037c09b848d1862137c1a5834701c212245de82548abf35e485944939c0a124c73981af2049124e0d88e06891311cc5638360890b1bdc242441b9b42106c6c744858262037c1cdc009105108ae1cd841281bf1bdc115947b090a124c0be813b022a46e41e68491091a0e6c20980df005e0e4c06e8009026234d48e584890d8e1b4426f86eb1baa52443cd8da308e512260be91cb0da21ba42af92331ba90e6e2c4879c81bf1bdc115817d23960e4c1a980de8457002424486f7069a1bc4989839b25520d1c11581a507890e6e098935a84574aa41a381a5072632d409884df04561e041a5839a8f0311cca618d7921521ec43c042c9859235f2322d2e525b5122637b86f1072630c400484df0dea0d341a5834726260384244897711d63f545a090a71b5a0b8c4e689bb06662622244c4890c8a360a4bbd1311b42429a475c98312fa25e44bb86872521212e5d08e8c882317ec3038410883317ec3038418905315bc17b47c19bd24232241c8eb09051e063c089c68adf15bc1794793a14a44bc0de8e788e5706f4733471b836a401a383c87905ed167637b850489171a9c35486a517a9122654b8a9d085e2aa2008c3030021002637b8008890305f49de43a180a21e4a1bbc1431f310ac66bc8d7102650026004850484ab354c50a41339f9a072480c40fb9b26365485b825521e9005e9398f23035e387a004c0fb0b0a1234245848100120e4c0988017013604cc37780fb0b0a0e4c0048017276e14d41fe862b09161b44375821a802f03ec2c281310726122c246848100121c6c05e8017026719c4304867f0da20bdc6cd885e802f1bbc37880fb0e3614fc00483fd0c561614245848d09021f04244847104fa1b449fe91cd27ba01ac13986eb02624d6c9c786d109be1a0c099834d06ee0bcc11e82db2b42362412683a116fa005c6a98ac70b3a0ac4414401782ca363c3d88d5d002d0ac630982f305622dac34486a90d7e218c42e88330e0e4cdc5af42b1856231fc5c7471b801203ec2c283930186027c24086f10a5a1caa084c10919f5086e8e695b0801303ec240848b001246e410d832525ba0d3438d421b81f616141c98489109618ac6ee821a909703ec2c286f109021bd42a28ddd0a591cae37a8544883706fc72743c590961cac58b8e331e2d0b267118e7703723db2004c0fb0b0a04c41c986f50de24fa4240848b091a1b4426f93bb052a376410a86eb069a0d1c1a581330d06366c16a80090c564aa4b0588690592212ca6183c4859328542ce8ac7189e402c8468f3d036a260a004c0fb0b0a4fa4238848d0902122437882952362093409886d109161bac6cd82dd277604cc0b2834b068e0d341c98db304fa30c46b783a101c22df46c587110e6a106c164910d22621d0c6d08008859330ec40f82c9153d106e6c7841b214d36860dd81bd1c391ce6196833b175d086e65a84148263022c9f34017a4461c4439c87670262005c082821b1f39106e20d8da08f1342646ab878919fd381e0de8e3e9c0b422472981b7200d37ce4e38a37065e27a26f8d0b320de191c8524417934a10dc4d743c5882e0f125cec0bd017e019255dc09b0549288e72781b7200503ee37880fa81bf04eca3d802f01be584a20bcb6d0d4e1a9451143c5946628f455d8a2087374b7496d95a1073600e411e40fb81f605f4aa686f707261e741e6850d00ee4b741e2834d17390f167058113069a0d1c5de4361a16639fc0de913a81f71bdc1c98cb501f64b7496d850d06c64b941cd8087014e00cc01c8361044e37b414a40fb8dee0e4c65a93e9078a05ec6f880fb082d37c620b8e051c15105e6ee802d082e37ca1e2c6f727d20e4c65a850d078a37c407d8413005a37cea618df29be31bdc28683c527d20e4c65a8df1072638149f48e071c1707ac3638d53158e45b2703c34d262538169db92a9068e20ba6f8ccb51be137ce40f91649be300b4209881f2986459a6f6c065018526067b281ad204111ce4c0897f12f611cc4bc4da58c8e44c26a2d0b32276) (ReplayFast.packedGroup 6 0x4232395c69b091a14fc1e295510e5605ec0f547fd8ffa359a5a0ccfd1ab11f8e91f887726d91cae367853f0186031caa8802f06822d0439545338a66446a3cdc7e30d3239540dd8e20813f4aa49db80c3013e1e6a6eaceef22363f7c88090e504ab03ac12a45dd8a6e17726e2c5371c3d36c665281891851368e36985fd0c060f84aba4d6989d631720edc09103b5341e053965a99c719a433e925f0035134600d836909a133169dd82ef0529074e334867f0cfa074a626c4e518b923de3d8856b11ed2bc62728af0962f25046d887068ba7174c1b98ce29627440477782a721c9102639893fc856700f420482b2932f072c0e48e9a8f7f33147474601825218042ae8dfc8c0304a430486070bf618043df85990b3648cc6838564825304a437d8b13021e30b42ee8997162e28e24cbca39189a44e2295c4db261200ea1e1c3c3132e14aa626d0b11c3206f408995b91cf9236e04d88da96272c4c6f2855c962704a437d8b131baa31346148ca5162a28e419881892049313670f8c2c962716546164adb837a38ba4cbc3c306760cf456d438d871a265c19e833515e5265e5898331184d1e066f987811be60cd419d8b768ee3186c62645bb996617441b0438d946e0e344cb452b938e0ce44cb43c3962628dc19b8b9682531bec29581291afa368c58b916909d61dc2094c52b0df604a42dd8e7d078635f489c914b216245a40de8dc51c3635a26e2cda31af90f0e6be83c31b460e1411f8345241116ee2958d7d22721bec09494951b4616ec70c914b22d235a67c284750ee1284e9d28595018d1d6e0b5875a941b096c9ea477189ca284a3adc1771f4516f60b981671fa10a1e14390c70eb643f216dc2db1ad116ee089809b14520d140d4421b9bb2086a295c1290ab9114e0ba81671fd910267228de91cad07c6339849a825304a42de86fb231e387c6eb81290df616f470e8d8d1c3e33543698771014e10245068dc50bf217f40f8852b0ce654fc22980890bb64a2c2dd8d5a9c3f5a44aae4e1da31e1102708c9ef139a0cac4cd45bd82521b4c37d918f12d618a447893d10cce19ac295860d0c06384414b82fd0b7a176c6ad94c30e36124c0a080812ae9384e0448e128b77170c2dd4e19a16206ec7c24e0784261a0a3b8c9f1133a0cac4e741299c0e1bec08786fb025238643b884409c33554cac88e191c3600b46ae4e1ba77a53142f880629c334e9434d949925d104a64b586290cd637540944e15948a23844ce4e1381021122708c3e10881383e1968c089c171eec5bd83351749381e6ea8d7c9c0b0a6c13883549c0703fc9db45a3810a168a6adcd5b21650a1e7018e65050e42ea701c285050239726f4c5a71c9905a60b48faa802342cc889912121da3c1c7fa81cd002137966d285649baf1c6c69784929bab07842b24dcb806208926e2c1a7283e1a0413f852a9b5f42ac7f681cd1e012b5e19e8ad693770ccc19c89ba856f17fc15b41298da614946be860302524f4a590c9b516422ce26d6d3f501364eea6d2c19b19a9368e9d284409b4337942b64d9fa472139463e4d95839a3bea6c9d17303c24aa26c6d135211215ac8974d7d9afa42c26c5c273007535f68b1856b22d104a60948ddc9af3044cb214d77952a2a0c0668ab29ae33bfc886911f21ce00447f5484b90963b0a6afcc5101662c520d9cd5f1e7639540d990089abf357c79281af1c41357e0dc81ad1c81357650d89f1019a27726a9cf911d5207347fe4d4b84ce07521d3c01b07660e9c6ef4cef8c0e33bc9014d359e0a072c8214a1580625972247c01b06d21ecc6b68def19ba353c2478d3090a744840b48ff48f8f18bc56643958f8e0e5238cc7191d7e3e9c0e790008e331c6475681cd1f291c660e581c91d390e4642987191429043608683909a130ae457d45bb8b76530a680c11926e50ac61588b8e81e7191c77e401581e6005267dd58521151c8e0b6872290a706044294cf58d9657f2671c61b1abd187e487861e98d302a463445738c3215ca1c8c1670721338630a96a4862b094c18a42bf84960afa1d6c3b707591f0e49387c2815f185c057478b80a61e2a174c69305d1327e138829886df1a2c1b74c7f8d124e6247ec7c511f92f3e3498bce978f18bc5e34c3b8d6a3422618c0a71a012f560538cf48733029c1cc46df9dae3f0a2dac6df0d2258d212ec5b504b9000e00194b4977b50642d04ba19b3e411c1299064971f42d46d7907096d73fec805864720052d7e6c69076968348940f54b17a272410c0d890b08e372c5c38d8f3903623c8a38dcb1703761c6a58bcf69211206b48124aa99ea63e243238f7c953f44046d2913c953b05cc0b38fd2952f410c7c281ad2161283617981f105ed24c63c9839b0c8e0d82475c281050a390a16dcdc50362352a011c6470045084eaa182db04260a5a170cf691eb60b847a248d191a2394a107c031041e217a239c4732161236e08981a88f2b391c823906920ce1e5483948298a8a15243cdc4610a591e06613832d172d03d66e590b481cf03d407347698ed2560c84547698fc606f40dd8cc51c051d962c184408e57500c0f54133826641c2386cee9039a3f62363cee7039a3f5a322c01b24a62b041d38dd685af0b5c01d459d810655222b7d03d1d6a107c81a455f8e1a3382251d28519c503d607a84a2815715bc05588788923)) (q (ReplayFast.packedGroup 6 0x437a41fc83f036206ec790483fa00606d479a48198b76356238ece19227118d622f95a72c090f762cb8d99023a31dc61d8c6907b917dea3d947f09ad16a61da87168abb406c7aa81ad20e9138674281ad1d55054e0a0813f26fa054a25acbc91709113e7b382e5218d0fe6230849e872744dc2558fde8547127c1fc84a083831eb4b1f400d8cb22a6437a81c118de0e4c2b4800d0aba113c7098141054612d42038dd6896b15a42828d9f22d1113e21985690a0a367c8af439395324e94151ca990382003437a83930ad215742b484412262043c5c8832d1831003632c81c1153200341518b89021e2552151ca990dea15a4006850503822a641518c5d068a30046b4832d089e44b421b8c390a7211bc462444f8ad2384c22081410a722312151c4330ad2003428281c115320a8c29c846f118a31f2151c00d0ad211046cf81c10ad21414896832d068a3062006c56903822a6400682a3072710cc21b8c38854715a454c800d088214dc47884612c4a0a8a0e0ca990dea19640e084b50baa2e7a151c5370f25070654c86f5153212d432c81c1054615a42ae850509ca1a9c6fc810f0b520b14227863485472a6432c85690382141425a84e5021e0a8c29c846f118a10cc8ae9685103220141f58bd0854715a4220843311ba1c7460a41c18cb215a40e0855d153212d41c98441021e0a8c19685f7085a44c21c9d3a5153107061a28a990a6e23c432c8569001a110425a81c1072610b489743938baa315a006c53708c21a6c8b98195001a138404083930276485a270c6270a6e11245099600889f13846fa844e902345342558fe8896b2a6437a84b48eef2ffc57b8b2d258e2e9a25acb87096a2a6408786a708ae14446058971065a204225aca99096a4e9454c84b50cb215a463888f10a6e1184b128441187e2c2432780b31cf112d61a286590ad2141457c8b870eee157462f8c031bf237d425a47778cb22a643bb853908de2be42b48505107e2c82237d4c5027e11bc8c84b2197fe0cb489a47778eee196257cc4e118991dde61f85690882141421b8c0b09ca1c76196912c86d71a1c2e5836a8bd344c42b5908a89e313c438e885d0bd21dda254c4a924d92b7e27292c891bb138446e4add8866585254cc34d15312b5e2e1838b08fa2bda54cd68b0cb116a660a8c2109c216a24b8cc0b294631c246ecda111b91ce622b89168cc30cec1968b210e72198457b43eb8d1a0faa4aacb73019a2da247fc33515ad07062c981c09023062440848f58d0e18540ea42a398420a8c5fe45cd91c217345bc48e1866e0cb419d8af88c9b1934470833b15bd23960d68e8c8fa7184c5de472d984238745ee44098c56102414d472b9dda3f7488c90ff04aa438a0c8c0c50322031a387d55f036206f471a46bf9cd24c3c83a46618d1a483232cc345084519365d2833716390e5e1ea864d06620e5a329c5d116d918d65c68c8518ca0cb431a46438cbe53ca211c1290df2108a31ac6a71c3d0e5e32983968bef1a9c61f8c4b1c3e2e022e6c32d06622b722cfc6870d7d0e5e32f86590cc20e5a2c8c0cd165112d61628df2895f30dc632443198aa08cc2cf442382521bdc2114429a40202da210c38f0c6a1aac2c8845707b223d4406880b0fba20cc3fb8429084223fc42c84af096a190c21885cd238e2b4467a872d04de034a211c1290bee1c3c6518c191936185419a868703a90dee318842f086a02dc1bd84228e1f328c60c870f153231f2387c615066a1a1c36d8873102631bc2a792a9189210d465045f782520d243958bed18f630d45b3826b0bee29cc3878cad1a861eb447a470f97da0b1c1a48b6712e2153c6c9852f12aa316c29485fd0e1e4bcc58e45f78e5630d41a48b6704d6301c3668bed18f62e943dd88490f5648fc40788f5195a29cc1878d9312aa316c1e886171b5217da395c72b1762302c3578e288e5723943e98335069238843958b53169318543438b488e570cd45aa8181262a48fc43b872a9c431a1c19a936d058e1abc19a886b1c42466c70ed69516ad23961a48b2904d60cd44728bdd1c3a2d543438181063d38a630a868728ce30842a78e29182a138c8f78871100a511c6174e298d0e4aa45fe929f10e6204c711c435185d3886435921b10e21b2422b94be9c3f115c0c4881118a9255e5ca948519510b7e402868d0c26174416f89569c3b2f4435387f509c621c4402944717d1386e973959e9be704acb224c0f8d221a3c6074bc986760cd45b848e58c2a23945e44de985821dea17ac2c305e90746aec82ff03a1075636d886b2436062428b85150bea198c0ea4de5826e048a5c5cbe117153276315806b082904a61a68128872f0e5c28c4129825228e2231c46326112f0e34d853725d11f7e07687df272504a61a2812892a32f0c5dc43078c2e0c1a094cc2d025230a2408c2c50d1a0e5a094c1290df632746d88ca508ae4e946289577102248fc5f191f106922d6a1cbc6cd072d23d60c488f48263115ca7941298df61a6c098853725d20da400d89510251074e33881d28e570cd49b64527846a149a098c0091472141437d839302621cac50984928e571bec28281311b8a0e4c2ae872a8b7716ec0d881b51e7916ee79381bb201504c637d8505274a0e4c09893b71bca4d6c2dd4de58df6141429b848d07264e949db8dd78aba1e6a6acd029090a) (ReplayFast.packedGroup 6 0x117c02080612892176a020cb0301f600fc02088ff03623c6212ec09304060d3437d858504a60164006815702aa51ec33095b903c60ddc1a4816f04fa15a425381c7271e09cc2a3847108be128433384d301f60f0412e85a3011a091c24281fd107e1d842dd83af05660ed40d8902c8b77200438a84f700a6013c7684485a71e05bc3d8897117f21c4438b876720ba4e1482740fb86ee05bc00684a7038e03ec58181fd107e1d84400840f076e1c5427b804f1dd606ec745440f8b7612148144273869a1bec006815700b214ec20780bd052e084c667860b04e611a401d83670d42132a41fc83f130125c64b890a3076242424b8c3b5075e424a4a9c3b515e5238685186bd21511c8e83686bd20e505be391895302dd1986129947b03b20f12129c34d0df61614049800d04a61f5c33047359b9e1cd23ebc4d500ba1ad4415940e8cc30d24049834d038e19846b081dd048a382c6ea466184a6024ca074253869a1bec2c28093001a13541018ddd04a608fc55485470c564ec420a425386920034049834d0df6161426a82030ad20f140f5828f0cde1ad470583c5001a094c0d7428fa43a054a129c75b052a37746ec8d6f2776129c0e382530a8e53dc09f8c9d0206001c8c18b5503fa1d7439f814b051e3f62129c4a7038e11c424a8253027600dc017953b0739094e0448b6884070d3437d85850ad2024c00684a7038e19840ab947b0b9a079c47093b32b7225c41a493910aba04541da82030a8e102caf781fd0ec220043eb84f684074ecc9c8856908e214ec06380c5010600c4111823d040623fc2d48ba104a6095c6028f3e822b045484348ff807e010479f48e18cc251ec049879a8b9b173447088fe8cc30d3437d85850126003426a805d0cc24ecc0f58151047e20ac0428aef8d6a0e72330c34d0df616140498661069a1bec2c28093001a2bbc35a81530f352bbe00684d515de2c86a62879a95df0f140a0813f01124afa330cd6f069200342b484a7038e11c490e86b50cc22c840ee83c5092a06bc3ad85db15dd1d6e0ba875a96d335bc04381630bc62bba0d7d087035e408a577cb5503fa1d8440084f7076a2bba5aad0750d7a4232590c4d503d608fc55446618b9a198447f4aa9a43a1ad4ad5839d0112472a2dcc433095f12bc60543dd848a1ad42dc83dc953f2aa454f4b0396d6363c0da87c09057026c415416fa0f205bc0b98f3695e70ebc1db914880ab2bcc02a804f1de92bce090806e95532aa40dd8b8e95df0ec48924975813606a4014882a91bb2374843482b9ac2336c0ab81a88eef15ac0dd8f828a6701440278e9a897707ac0ab84bb0d06550c299435fa11615ac89b41e783ce3cbc0b8908685670ed41d791268407014c0278eca83cf05d40b68f66822b5474811409383c2024c0068553069a071c3bb81150a8a15041af84412aa21b3c37286e308be0d241a281e7040504563bb8093001a154c1a684a7038e102c203834903d2079c462947f0df62e6436786e3274a050409f8817010e11ac08a94ed28b61a0c8e186b50566176c0d8882b206e40f435e901c905720ac5cc48c5973220ac54c481797162e1c2198571102e20245ca926d17191dde049800d0aa61ddc1af844114251dde049800d0aa60d343bb93a517160f140a08e13142620ae2198b868eef00342a9844f869a1bea1c2c0fd2381024e0f08093070a554400685530a82117c2a286e30dca1b3c220834d038e0d241a281e70c9e080e54c849503220d0422786b5099a1904aba80830102177c121813b006a089c10184bd03623e5c757901d202e095480844bda22a3f6487d88c51dd11226a3f83c4870b00342a9809308820d343278a12851f191c7f0409383c2024a143c28f1e59024e0068553069a129c0e38349068a07a40f3809328fe1bec36786e3274a050409f8c2d0112021c04081631c2600d4017811528b60ddc6c482870816030413e83412bae470c35a85e3044e0acc1968385040612240d88eaf12ea405a159c007056612f47ec8ee9118a445225ec56b11ed0ace88b8fdb1dd609548704287801a154c1a686fb274a050470986cf027e021ca2d8115006a00dc0b18089185a134450995d723861ad42f1828704fa0acc196838588661dda159c377000e2bcc159856b035f06bc73842b39d7a42bc159878b20ad0a1e0068553094e071c420822315e60e1457788f70ad60a1a227d1db1c0d024e0f381e9068a0d240068553069a129c0e383c50816101c20786fb0d9e1b8c9d28a99185a20ac1a080bf1062157422784bd096e4c8c47b821328b6001c58181ad1ec23a140498f6296073e4c7558255201d20c6196883112aa0c3c5d48bab088e2e9a4aacf1d03623cb2418c1bb05c65602227c17f0aba2bcc4aa8b03089e06b455788f690570f14006855310822d0441584b7019e20c4060482b8aba2d040068553094e071c5798955089e06b441591c311ed2c0e5798955035a1f02420c32d066e2102577caef15f52bce7ff856b20452bbe0c4843316052106579843315dd1d069d884d88e6b3cd47d490911082428c39a8740953320fc4b84a23836a3caa39ac7352791284e4cc8a23036206f471d49999cde40840d7908491ef3ffc75e90810126420a107c209041d113e47b844e92e3260484249559eca3c7c7878f671e5e15ac4cc48dd9ece06e473848c584aa))) (q (q (ReplayFast.packedGroup 6 0x43549db808301ca07641a4821302de1e3c121864f1ae1008e6d1920280030034020896f00025884a62802d001a01042ab86d328760d1437c800123a617f4301860712de5884a62802308ce011402a84ff2a1a566c2c481950c1a15a425381c72aa253946d183770a52020c14b821302ca082435085e504e635146de83ad0126080c00181fc80ab162c26b95c709a90116020800d00020764b104023abf600b2000c041001a25bc2ab84670b0a000426b84d50d6a008ca6281410112215a011c5690df216142c38001001a0104a1d896f0aae1354ab284a7069a119c26b86710d6a008c1a28e0b1cda23740f38db3078a35bc06f81dd0762071c29986bf04ae011438b84751e5d008e36981c72aa207ac28f94c5276e47541a4808301ca177c13e82431b86008c320806a8047362402a816f271e055407d87350046523a000c041001a16142c386f90aae50ec4b785690da6071c02c815728f633bc0ec920315320f142fe860d0c060f941f385cf1b4657ec14b803b010a0394104820d07f605bc2d186a1049a2c0c02a84cb03fa37343ae87610ec61ca438a806d007e000474393eb1edd08e622091c10c4e234c37341038cce19ac26b40c98826334c5ce404180820d340068103047203241de849308164df41fe86fa881703fca3d91c11c2604ec017846b01820edc26c43bd808208e438d40c98472040c020800d0aa61624249871b28f60a3c06481eb09aa19bc35a93b32aa24a0c1de82b527b908e608182392396384c11c91cb001a5314a39947b0082154c28084d524822aa211cc1e1001a0d340208103005a554c11c83b701fe32d41a28974876f199c4b586fa84730d1470195b9047e055c11c425d9c26472a11cc5530b1210fc26a87d70739040e0818041047200b43c98493069a1bec12e94c48473040c020834d076e1c6c37d83fd027e050401b8035005e02240438081018608e406043fda74a16540c8423992d6089c11c43dd876a0ea48a943b78136040c020834d0df60f741a2823f1ac20edc2ca896b019e4c8cab58ded2a064f4a1eec04102060d3437d800d07fa25ac1a28667119e0f721fec04102060d3437d800d23aa05443138071068a1b9c33383dd83c220aa1afcad9096d040e081800d0aa601042c584f926fa12ca139c4c30971000e028875d0ec21cfc001871484734f4c9c04103801a154c020858b09f24df40818a9682973ddc0d69030820700342a980410b1613e49be8569094e071c1a4834503b20774adc816506ee040c0a581fd0eba1cfca5a8203ad063f720a5cd611be24b4c049cec320be3eb483d825520dd010600680410b0e0d3437d86e30296024c1018587001a0f14a3d947f03d60e1426a420380820d343db800d0082161c1a686fb0dc6052c0498b208297101ca468239292a1504031802f027613ea020c14b00821be4049834d04060f14509947f04a630b412ed3a50c9d094e1af8253201206dc72a42038296024c101947f0f35080e0ec800d068a024c26a823f02961e6ca6291cb08be022457785f68297080c1a2809304ba503c101800d00820d1437c86e30d9e56e408f846b076e0d0434186b50bb601040ee800d068a080c12e95b9023e1b8c367846b0df20edc1a0868309860e846b083490d6a091413e810306ee08fc9e0947f02ca0d3425381c71b7a052c32787f1097a09cc8478d9d03761d0a0a5c203001a01041a2823f27821b8c6de8d61069256e408f86cf08d61be41db83410d061ad4122834d0126077432084c304fa040c1bb947f04ba059425381c7274a0ff464e8d2907ba052c5be827282970e8423f92230e8a052c6ea81bb1e290f763d88816876f026c06091d5274a033a12ed47f00821be437186cf01260d34006815703b2078c9128a990c9e23149d28c2d10622d0425d4203868a024c12e820311b6503a129c35f0ad606c4820420381260974a078093001a097426a805d00821b941a287d704a609f41a486f90dc61b3c1a684a7038e026c6b081dd2b720f74234810323c6080a159c7c116be0b8c6c7420386ee05bc69b85db185a093402a827304063ebc838907d20c2095476242739b121fc4911874502963a7c7e3878b1f75097602083450df2024c1a6947b03b22a6432793a5185a2314418835e84a700341a280932766094c3eb81eb2b72054408985df153d094e0068041068a1be4049834d28f6076454c825d0df2094c488854084a72a6437c825284bb102c3274253918a4e94420835f1859080e3bb835e80830d1402041f991c241da0aac1fd0ec21c5402980511f6e3f0435e8fbc81f71c8c832405592a6175c8a383b122c10106006825302ae1984adc947b02aa0164101834d0df616142b48093094e071c0b780410692078c3f38377153201542a3847101f64f141268b0303fa103c3b083b7100216ec27b803f1f0503ee006845f08e22a641bb816f094e071c250866709a61d541268b0303fa103c3b083b7100216ec27b803f00863dca02aca9906ee05bc2b4800d094e071c1f4840b017e2a7c55782611b9a02341d2805503fa1d8c3e5843d03f2010c03680fb180a3d4a07dc04504963d2202acdcd15320ddc0b788f700de36ac02a803f00863cc2037ca231ff5015602a806f0b523a0423a81f880830034049825302ae1984adc947b069a1bec2c2856903c60974205854708e2) (ReplayFast.packedGroup 6 0x12f4a7e847128f619fc2cd8529034e21942f780148247132c15691c929f50056a6a94c7003637bc00a8cdc822f003c338867d0b2e16642bd84d70222048c0a683a32912045c2808a04822f15ec007812329e2045a091c57b097a53c405d41179c02132c35e82ac822315ec00794f107f602eea638e00813336fc6298dc8803f531c247400f801e521c2bd811729fa14ec00f809928f619fc2cd81a70176089404180c6817751ec33f81a70a5204b4a7e8471022205e41d785690036010c1b485970b36166405d8221024653c41e794c704820e8c6fd94dd29aa129c38b4123a8f619fc0d3822102f2044405d827d0a5204b4a7e8471075e15a400d83690b2e166c2cc85bd29e20f3c4e583a3094e0904a6e855d09fe083208bc00f290e15ec08b86090bf60a5c09194f1298e35b46a78d31123e36e2091c6090bf60a5c09182210af619f433884d70292521c2b4801b06d2165c2cc85bd29e2272c27d80bd017e333c09a88272a89048e2cd822703ba14eca7b41178cfa19c426b867f0cd21f8430483290b2e16649d9855f03d60e8ca448a4d12f62ad45448489031234f2007c6710cfa19fc3348ce3022e11dc2bd87e10a8e0fa423b84c3075e006c33f812d05ee53c46de94c71bf635b468b800f1a9d045e33e8671022e15ec26b809b0292175c1d785690036010c33f86770b2e166c33494f105ee36f4091822705fa022c270928b0e2a35ac68a86450ec207f400681bb274e348a091c01b0cfe0bdc3348dbd0292010c33886090cee165c42f8d73010a097c9458dc91ada345ca5981bb0c89045e338867d0cfe165c2cc84c30246045c2af857b09ae07ac1d185fc89f719f433884d709f619fc33487e1075e006c02185970b32554428f81eb072211c41d194b329121c5c5528c6b19e50a6630485fb053235fc14640bba7760884a72808d0176333a303c281050a3322083c16d24a5023e00d8369020e023c3c4400f88ea003a301cd51241e4af41464283803633446ba82831b9117f6a44897a8bef4da4a3b45e98a5e14c4a7044fb96ca13ea294c52911d2358a1d7c01b075e0ec46f145d78f5e47422e7c1cd03f916ee00d83690226551c2dd45bd9b2e34e40d88d548b7710449ec45b3866a303c8f744cb8996358a2b2d329246d157600d8043291e36ac12b88848a8319f4338847709ae533ca4493a70a02319a299c7b906820872294c17702ea355a28fcd2f0682151a280cc6b19f113fea6e801b0086019c38b8df689f7358c0b58d1a89c3014c0288d1c8997335c0de8dc089872d0467e8d33036a33fa25ecd05197512ee2b48553084512e603b8071089512d608c8d2489672f843d044a3805201cc09e449f8b4e24e2244c331067a2a4a242c07700ea1c0203dc74500f511fe302860b0bfe35e2237c48d0a0911ae57c8d68889f136c24f443f95322064323806e866f0cdc536443d8e1e1f9202ac055081f0d1c08786fa80d701aca17440b8d522a0a1fecd5307fa3aec0e78fa287fb072c0e48e9887f7330c4fe40a98152148c0d143bda926359a1dbc33b067a291a1afc6c720fd0a1e1e2851b005909762708ebc84733e4c0e68eaa80ab1bc402a422386760cd453541918b66176a02ac2870322015428d802d0df60a1c02a851b0a4600342b281910da6349408f8119044609746f080ff047109760068d250232026c37d959108ce09740a880c5010a4e04b23425d8df600341db825d1bda021406784d9073a18f41aa425daad61d02111c69b06be304a02ac28703221bec8c78441231e0152037c22300de06c40dd8f1a8447419c7a781ad202906460c8800d050e51cca62851b23960224290959104ba1bec34d92d482d31d6c2de816920f1064637d825d032251ec143800d1b8a124c09f814126fa1b9401b80350112021c0b18063035e0e0450983b51c0a088c3ac93b51b7a0ef41508c2d0ad61e541fd8051036e3e921fdcd6f291e23ac3e0425d83220a1c37d86270a725804237825d22e50646143800d07ce1bec0c888f1231e04fca5c814083bb020c04394b0832306448b981dc87cf044c69241af835e31640de81b11c790ef60068354875b1bc437d42878de200342b1427388be548428584d684ab464c610425384a6446a07dc0fb0ab9094e83e81bb1eb906e67b28e6f03724212081c45f02064c8426a42438866011211bcd09167508362518d548413092c15382bf046e1db43c3415382a617da0dbc1b7037a06c471241b79c4e06dc7c541e79fe6095487541dd828204fc040958a832b3d6c83d81bb2231055e22f84d50206135caf1849a81cb1afc70b80e482ab119c26a84d70d6a215a0a9c45f02a501ae0aa806b1c9105560d881bd1c6d03ee4aa81bb2b010396143907480d706dc7fe40418d021362011c45f09b100862f49136801b010400680230042181c2fe962100020d3403580e528e600b48ba80cf1b4503962ab8b4f088235f42ee8c2c804703940118489001a01042ab80e5288200042208023069a01ac29b8a1304a630b2072c041001a01ac01185570a6e2c82035c001089d01165e48e0f0969008e000800d0082155c1a686fb2ca214dcaa894e519de01ac02280cf276e008a035d47b298a07aa022c041001a00041a686fb2ca2011422080558c9e2a62022c04100020d3437d800d0aae0d14b2891ad2aa21b8c37281c7032a)) (q (ReplayFast.packedGroup 6 0x1cf495b415f845e16aa0a0c5690cb104363df8f3a8003000437b8a451402286c94a8a3e817353f40a0813f298a020401780dd0721000608694fd0a8e15a42bd80b9068a000421184670e3e135c26a839914e61a8c1c5810910e620cc0a48beb15ee033464a41498c5e593205cc0b9021a15eca7e85470292119c38f84d70d6a057c091cd7715062b3409183430466299a0a4c0b9021a15eca7e816d02f21bdc15880cf02264ef40a68081029105e637b8ace82db02e4086857b29fa049437b815f02c72a8c55c8ab31c364b320afc2b102264ef4040814902b73f540aac0f50d7a053697f90ac82930284a00410d8292043437b89411ab9052608686f7148a280450d89cf266e21cc43887d5100a277418783eb142210bc05b84751ead04d60f28c30825b29bc5598a83159e042c19d812b058618545e74123959e2534566410d817215ec54f41098b664db206fc0df0592191c20d81b88177174462740b98a8e02e42bd810d021202ea086d4fd08ce135c26a86b50782178c0aa80872779042637b80b90af6151c0848123021a06bc06793b5027a00d401788611bba12bc983842f13324bc4165412384f204369da93bc8213168c9da85e88173151c05c83450212043437b8d5c821b00041cc85da82130d142b4842301771bdc2e180ba81731bdc0848d5d0172151c2a58109021a09e46ae411189a6135435a948123f1042637b85470172152c233811106f204249da91f909ae13542d885df1995042600580a708ce33c41e2852d0f1e042208bd1fb2b8104469c481111c1629cc6bb861f23de21c4435879123364c0c5bd8c150fd22ec2088c5470172152c13c810d864a1a843c785da821729bc1878a828173170c05c86f7017502e62bd86f701721e6c2d193b68173151c1e28279017235da084c5df1b450416551842f155903fe05c81b281b355fc0ad40cfab12325a05dca45144e28041ad8a1a817355441c8815f2972058205ac1670b9d02be08d890c81570b1c1914099854202ba047c0ab05ed019e35787fa80bf0b44236401f81d207da00dc5690ef1005635585ac801f0cec174400b8016359c007805f0cee002c00a84a303a62c04253848500ba0e9c02c814900b60134005801b008634ac6c88ddb1bfe059c12783570b4e0e543814015801e01cc03b805f00162b64287808e801f003c02f800b0036010c1b48d6700ce005456c817d29e237fc1d9801f082210641e4879d01fe521c253808d1a92091c04c8d2b00a2059c956810c8133002c2608dfc803f003c02f801f07925234005801f001e0054a788dff00be026405a8083088502d60058ad90bf6166c2cc8227044a04dc67640998016006c1b491a90531007e005800f002a2b640058de729e237fc6b3805f0036165c00f80b5085a0fb466c85bb0132339a05ac00b01b237fa00fc00b0e6637fa00ac00b1ace019c007805f00360da428280cf2646129c00a80b5011a0f24208805f0b2e002c99192631bfe12cc6f3801b003e17241ba842d141502d600d800b24c637fc1d980430b2e166c0b1817d02f634446da8d2b020a096c4a78303117d007e02f80cf0016359c00f84810133002c6754015802a53c40058dfe811f2244242805d00b6016400585971bfe36446ed8969093d017e007800b0afe37f200fc00b0ffa4edc1de400f8afa002e005807300e2009c03b801f016a023c1a080990a1e14fc060805f0886003a04cc08f0682002c00f80b500e2009c060805f0131023e005801f011e02d6242805d00b219c433e859713da2c04a4489371272171c700405f801601cc038807500ee182433f84bd0a36159402f40999122121402e80590b2e222c44788930b8e1cea007c05700ba12142cb888f1126003c444408f803e0eb202fc51b0e6d007e2c3800b00ae01742bd867d0ce227b424280590b2e1614a44893712722454007c5c70211002e00794f10016017a007c01f0016003c338867d08de542c1df926709b9017e7008db70d7a37da00fc6090bf653c400f829b07f602e408b8135199a0a0c303828d1ba2181c00d8d811a2e33749c1825100be05b449a837321ed007e33486710cfa19dc33f82f70132366c04581170682002c00785970b32007c37d834d068e0e740478dad034a150429a9322811f53c404c81170682007c005867f05ee0bf433486710cfa006c1b486771b36022c2cb8599001e1bec1a6834b29a60e7468a94dd0f6604b46de84c3046a531c238808f1a9d0266a78867f05ee35cc005825f1c01007e07f800b001e101c299809f0a89002e05d800f022253c400f8341043a02e405a810b0036010c37a800b097a531c6d38dc91bf636e466e8ddf1a9e272c58587210b19002e05a810b0ce219f428d81e10ac2002c26c401f801e044405d94f10682166c04c950b02fa1234aa39267010a022c1eb8225199a12f44e5801e8133006c1b485971b76053409182ad290e47242688098829b006ca638da71bde37eca6f89cb02ea223456041358c1217ec14b801b06d2180a091d4d129da1cca088c0bb001e0d042cb85db0222045e33f859b05ee08a2088c6090cfe17ec17c829700aa531c6d38dc91b024e0c140898881770eb4007c5870b0a003a00ac597191d003e37c800f022e15ec08893bb002a371c091947b0cfe166c0d385ef0175048ea3d867f0b36069c2f78122802b) (q (ReplayFast.packedGroup 6 0x37a447e4163982a0cd42e2415b80161ad405382d10e7a337c2268181068a14641ec8aac8247048c0ad926d095d056e30a8687182a04d619a81d482470d1409141158a761a1c8f7886b243606149a1868723de21ac084d21b28fa3192081cb950fd22f7207dc0010ad214c429d865902061a1c07d8c851936138c35391ef10e22014a238ca881f703ec55c8ab31a8e17445654105814e29ba07dc68723de21ac90d80fa8207033c6568ca3159e246c5f640fb830a4d0ca508c7c816321d43fa406f830a29ba000c6f7000201bc1b48a4514021a1c8f78429142101be37b80010af602c42a3806f0ad21964006956509aa53f409a406f81f601bc0bc40fb8162000407d8369260e042443987d5016e12ba07dc3450af60004058806f01f6250409640fbaaca0494a7e84d502c502c603780010a5e02c407d81030a5e0414656411183120e5a082cc5b186a2fb40c48105233647c41a48b66820b0da43e7811482070da40818c4b0d0e47bc43987d50385040e3438105066a040c90091ee820b4db443987d511ea040e5fe80b7181503ee56780fb066a2a52058c001092a14bc2bd806f0ad202c4082800d0cb20b44abf82f90326065c0ec821f020600ea082c941020a2b3c19d8a6e820b2b3c07dc36926da21cc3ea8aa3157e04143a340b1800214bc03783690162003407d80ff81fe0cdc52840ff801a0eda07dc00d01f502c600084950af602c207dcaa3159e2afc9b68a530c4203ea058c0b123aa1e6a07dc0b324020fca06fc5690aa6196206cc03300720f9443040b181b20f12037c57b0162000403780fb2aca151c07f846709aa53f42a380df0a5a559c1e3843e81ff071c06f80ff29fa440c15840df838e074c06f40b1800201bc2bd80fb2aca151c0e382790a3a06740ad816f09aa04440ac8081016105be1b4816e82b7151c0cf81c729fa4ef41a1808101b6440c0ad416f98b6325c65189590fde1f5408ac0b718f503ee29780fb0af6034c0e381a503ba316a07dc57b092a25045f68ba5061e094a037c001031a15ec0fe806f0a8e037c08488730faa18541b481ff08ce14b41e89307095e10bc1f740df838e56441c08085078e02c69db80de80df11c429781c7034a15a40ff84a7153203ec037816f04ae03e43238819278a0bcc70580b1022a23fc02785a883ff071c07f41fd838e12542a3835d03a756449de808907010636000818d0a5e15ec13c81fd0a5e55940e381ff09aa074c8fc41ff86d2250499b88710fda07fc5c08c4917ca31120ffd33710e21e443f688730faa02dc0ff8c7d17ae1fa45c841ff92b231920fed3bd03a702241c4418d8a8e12542bd818d18964c7443987d506d2070e05b8c70831b074c0c2836907aa188428b880d101e1f5443a83f30d3245f20c5c9a310de261a069c1852b2a307a00ac6630029003e19e800e81630f14aa8825c813326ec4c6832f1311003e19a8a4a80031bdc000800f068a316c1a48b67186a31ec1038cbc80031bdc000868723de21cc4098a011422004e21a8a3e80031bdc0098001001e071c29785690cb20d146258c710d0e47bc435919b10e6204c3ee87d518420cd42178435178e329c04c872c80271bdc000800f001a029c0e385690cb249dc092868723de21d43a88013068a2ff419a8189038a070c01e80ef0d0e47bc435919b243621c44028913187e2efc1ec86a910461464466826d04de116c22c963903f9004e34391ef10ea1d44435919b243621c4402887310261f743ea800d014e49dc09281c708e215a41ea834512ca004c19a818929e6219c0e281c30cb6116c22c826b04da09bc05888cd03fa1d743af87290dfa1ef4069837b1245004e34391ef10e6204c7118c0a801f000400780130dee2912009c52f00261bdc518401380261bdc4c240138dee15a42bd8a010d0e47bc435921b251e289c4ee8471043a06340c581810d0e47bc435921b251e21cc3ea896507aa21c44028797102607fc4b88513215a425c85384590ffe004c79d8e55266255441c841ff831e27c444c86a9031a062c1ea8439119a072428981ff0612198c22c875d139e0c2c37e88a10462290a10ec68723de21ac90d947d142107de0a392191f5d074622d86fe82f71a1c8f78871100a1b2431785cb03a225320a4c6a50291003e000852f0af61bdc0078cad159e061462d817b034a07767998c7a82f706140fb413181a231ea007c001001e04c429786f7157d04c6000800f02621bdc297868723de21ac8cd81dd0dee05ea0eec68723de21c44028873106614bc5ee8957068622845ab964f195504c637b852f157e1bdc2bd852f026105ee61088df17b904c634391ef10e21e5c64d8bdd028e1a9c1848b95273605840ee8fea801f000429786f702f6003a085c66d0cea054c93b400f801e2a8c09881b30d0e47bc43988330686299c541964f159a22845568a6f021610bc19d911482f71bdc0c2868723de21ac90d947d23d230fa098c68723de21ac90d91e8801f05ec34391ef10d6486c3438ab91546115c0988d3f152a060430a834314ce2a0c10e8a6f02160cec161800f20e90876abf80d914a6083615c843c82f7061434391ef10d6486ca50817b189107de1a18c7b28fa20343ee8c5b16ce10bc98b41dd989610bc63841d3987e1a1c0c292d128f906ce0c2892a82f70f5494e8517030a2ae20b6c00b0daa) (ReplayFast.packedGroup 6 0x24942c08417085a0f9220bc12100ae016420b81c7024248dc2a5893f07031bc409041cf80ba0164408915c824301c403b81cf08920f3c02e80590702135420d81ef1266048448c41cf8702071c03980710052009c02b805900ee10c406184450722162c91b84190a5e04f2090c381038e0174014802700ae0164090837b0956051c77c80d1039e40cc0d08343119510c60e3805900ae009c014843d0a6210c21c0c381087e4aa421c807300ee143a21fc1c70052009c02b8059087b068c1c84381838e01cc02b805900ee0e4491b84390a1a249c1c044398b0a10c602c80570f910e0603880270186071c0148381275e1062216c14711f510a602d805700b21caa20dc05d00b2427c7d790ad0e5e496220cc79b079d105e2bd81428823016c02b805907f63e340e68ea4881b228c45988ad1152227c21888ae881304a41ca43fb80b6015c02c83fa880301cc02e805900ee155c28784d487f73e7c75b81cf1ff10fd602e80570956073477b43f380ae01646d743ef8ab622a21f6c68723de21d438583ed12720dac48a43ed89ca2b745a2891c87d709b4481404180ba016433a804087cb016446c8fa8809b013443e8d408357016402b88a9072224640398029004e01dc18b81ab124e2454477814703ee3fac2b5850d02990f7e464914e87af017402b915b1e12107c8b343cf879e225437a889a879f0f3c44d431d89f20c721e8c05d00ae016438c43cf879e0d2c43f43cf8ede224c5828882879318c4b4743c1a7c2127403084d285af047c16b81a0877f5a6436e43bd814e21e407d43b7866a5a64a08431b84ce0ccc3f1831a876720940cb427383de060c804408b810a0224045827284b7095c12d864a875f1bd46e28562875b028467d43a79fbe072484542e987224cc417443a3a012409c0dd81bd1e4a390499893a707210e669d784d686b70d6c2639312872f0cdc4788cb10dea0cdc9d28dc523aa14dc58a8d5f021e30a41988e72872b25f41ca8ac3072e2a3419a839914be2d2453d439986962b121cbc34715890e5637a8ac4872704a44be4389a662056416a82f683e3199c0f8438180e201dc22588bc86f7230c75143799b2a3f9a1bad0430b0240e21b9c8ab12ba22ba139c15904e50d9605384fd027218d2156c147055902662e6809886bb3e4c4cb8fa486b7064c927435794ea0d061b58a7e866f2f8418440018aee000218ec05924f905860c9816086133234184834718190c2e02a965e861330b4185826b06110c2e37a8c8b17964a3434392ab2a010c261a58b4c84db155c2a9855b04da30b463a8ca507b20c5c9d28a3918a236c428b880d102610d465942f18c2e5702136c26d0aae154c2ad8a3917c6329465b83171b624c9a136c5530ab61a2465942638512162a120cc49069a0902102c3352356099c3708321101e0812120cc49153627dc1208c4704c62edc1a38bf3066a4c2cb55426384821a1c623424f8d0e0c72120c6f51891029697b80a501c5062e2c785d1106d05ee4db834d134626841639421135e513c4d8897302f61acc37a89b504da1bc43778241255226b40d282f12086062c8f7824f10d6098c8cd8850848350844d889a5082e4a7c4398bc713660c1c4d3417b801250844d789ab09ca25cc4d0814702f626cc35886f5136a1b444d186f1226e3fbc1978241133d05ee2d286f502f50abe16982ae860b18c490942f18312063c4b942ef84ee362a04cc0991c210ba679d8e8f03963c92165c40107ea040a06ac0ed083e0352164c68728bd06ce18689f103663082161c57705110ad6092894085632f6c0668c1e855f087c0d342ad8d520c22155c18f0d220b1419786db008e21ac2fa8c72814b029408142998c661c4a144c6f900010a0e5a98591167509be4ea847b13c109b64d489a3019a26820bdc9b5135626cc0bd89a084bf0e4c895425d95262ac40668a8081b3564406c4255819a2bb2114d297056a08a2000c5870001094e0c28189152509468f887a90f560f7c40786428017002c23f424f80161022123c00b05dd09060058d06846b002cb21422f801657ea114c00b055d087600582888437002c64441ff801613120fec00b08b90776005969c83af002c31f41d5801654220e9c00b090d070e005873c823b002c08e419780164d7a0c9c00b0f99063600593dc82f3002c9fe416f80160bc20b1c00b10d1056e00591da825b002c8e14123801612da08ac00b0e09040e005860e81f7002c3414001800203ec08186f70a6228c2081c6f701f6291407d80010a76286c34891ef10d6486cb5340fb8dee03ea029c8050c2a1a44317840d129a2d14aec85cb26a6092c02984ef0c920bfc07c8d4081f7040c000853b01f629cc1a28531195a2b3c0c2857b0a76325c3458531195a2fb43548115174a31b418782c32a5a2174aec8cbf0d6a31ec0a98d13095104565f686a9159e1a2c656845124fe0d0c1688b670d3a31eca9183d924da034467b8ed3101e075c18286648207000429d868701f614c48f7887310e21dfc4198791022a32146388103157e464c1a28c20820732140818c8504aa002c05386d506860b445ab8bdd168e593c65582ab0d6a0b3c588873d0c5611a41b2809b04350456000853b01f614c408a8123001a04b2091c68723de21ac8cd921b10e249fc091815b02c6056c30a84af2bca2ec43548c2f0ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9c402948485df17441ac4109821e325c30d8b8d143600349678ab310d6061408441458ba20512147c4512be905161478a01188a184c0a29307021e316c19d895d187d0a3e38481450a22286c0068ab3030a0a3c64b810f182a06941968b6f20490a3e50d81850d2e0cec46b414597020a3c0a2406f801a01ba147cb8d22f2203c43a86f925f22e920a2cb81171a2e640a28b8684d32cec134828f166a0bbc59884e5060d0bbe59d826905de2cbc1478b3509d60c1e343925116590bbe1478b350c2a1a1c1778b330db221cc4098b3b165a0c0e3438af506d62b5c67042ef85de2cac29a963116750bbe1478b35263a10dc4398bc715ee1ad45968b3b0c760c1a147c6f7167509a637a8b3883ff51ec14741b593ce49b44f0418b836a422a038c0bd00e1058e08e8d24812f18cc135818a803b025c13582690039041e0b18bf1188a1bd46218615020e2cfc5da83b713e9058e1a38c44820f0d2c62240f182c6320c078810682c71bd464241078c2a1a1c36c887310260c2462f95af190103c637b8c84816f058c37c86f7148a02dc30a943b146225b450840b78df20bbc36a816309f2137c2b48897113229145008615259a2d144398a430faa204c35a81ff142210bc05b95c1243e0f4c1f883710bb203c42c4857f058642940838f7a85df1bdc27c8d5c85af27fc37a8a0082c713e437b8a1a81fb18142ff80fd02c50b3e2bd82c38b0e161412f402785862612012d173033e009401342c38dea260c30a86870db225fc43988130dee0e54ad789788513015c0c6427f8d0e13c2013c02705ad09e601383bc84c7009c161425f804e098a000c0270001092e01382ee81b3009c06c420d804e0a22102c027089d032601380c8839f009c58b41b7804e36920d7c0270a5506ae01386008353009c383408f804e023a02fc02700bd0576013827e8243009c68740c3804e342a060c02704f102360138d0280ef009c1674075804e2f52039c0270e9101c60138cec80bb009c672405b804e48a202cc02719a9015e0138cd2809b009c26d4041804e218201dc027007500ae013808c8053009c24a813715d1009e01386f5009a24fc49280270df20134015807300ee10242868058804f013401583cf00e601c403a80770182009c32c88b8804f0f3c026802b018200a401380c3115900a61e7804d0056030406188a8804f01343b783cf00560304204805b00820174014802700ae048445a88b30c2a0e3c5a8914f085e229c29d853109460dcc0d18f79036a40ca090c3cf009a0304061c35108450306026968b0012030449d8059124103063b7804d07d9016602d804100ba015c02c843307be0dea035c4330431016e03583450de20134015805b081201cc02e805900ea01dc48586cd12c224fc47d86af058e14342f284e50ba231fc8ab84ad1fe101ae03586f500d60f3c038805b009a010401388bd0ac2146c29b85390946030c1e2406b80d600ac039807100ea01dc45c406b809a00ac02d8409116a1dbc1f6405b809a00ac1e7807300e201d403b805b10f622b445c876f0a9a22cc45788a9084222941a7840c80b715a40268659079d0136015807300e201d403b805b117200ac02d804d008201cc038807500ee1dbc2a8895b116622a42e583d680b7015c026855300b207ac1e7831d09460174006807300e201d403b83450e6e119c0f284dc809b010401583cf00e601c402e8029004e015c02c807500ee01343b7892712b6016c0d49613116622bc45285cb031215bc1f781aa80b701cc038807500ee01344ad89270ede129c1a78351008200ac02d8029004e015c02c83951166068c44f88a30b9608cc87490631f823b54809843327410136015807300e201d403b88b90df601ac4a2804d124901ae2ab85dd0801013637d834500820f3c0398029004e015c02c8511035207ac1f584331532284c09e93a529c901060388077089215a402083cf00e200a40138077009a0d140d4842328761112026c02b00e601d403880770052010401381a1068e22e2020c3cf00e601c4014805700b201dc0268121027a01ac02081eb01be1122035c6f90b2a14fc25c4041808200ac4528029079e01340908077116a0cd49b6887324c210a4a7a93af052a01ac0d782150d7a545c458404d824201cc01483cf027a01c401380c10082015c02c807709264ebc02681eb09761122026c02b079e229444e8331009a15e425c93a50a6a22d4457818904090136015805d00b2135412f88ac808300ac1e7807300e200a4013805700b201040f58343113e0484026813a82430f3c1e2871b080e5392020c34500560d0c44f802b079e01c40138041009b55fc060820d113901061e7858100a900ae1c081cf00e201dc224807700e601c403a804d25820104a72862b234a071c0e78121005222f4460957f0055013603983cf038e073c014805700b2039c1f988bd07ea0f44241815d07520f941e283fd049604ec9d782dd035e013418181b706b90fd609081c70a3648da1f9c1cf00e201dc224404180e60f3c03881c7039e00a401381a102421bc402080c3078a04f41d786fa87cb0f3c02b805907f610440d889968083048437881cf038e0f3c03980770df6015441e93a50ac2128c287804105ed073e090857f070204842c0857b082e017402b8059124a0f941f981cf07ea23521f2c3810242) (ReplayFast.packedGroup 6 0x4a200fc535003e265429f8a2f0a7604a4343933910e6204c50395af1455007e09b812b003e08144ce853b02521a1c99c887310660d0c0bd89dd028a289c4508a4318661e8a04ad3ff13b9007e10282530d2614ec0948117231621cc435887524c21f7490d870b003e2794505401f87b210cc31c9251252618c428b84250ae202540ba801e822f263c2198116840b14fc5228137868e04ae29f812b141e14fc0958a4507b2266c4f789db069a009c91d87ad100d04ae29f813702564bf44ce8a110c46099c9b6942710d6197c0e2412b826e04ac437802704ce0ccc311835302f61a1c9b683bf10e624a44ea412b826e14ec094898f0d0e04ac94982c302f504de4c689f113c214ec0948687267221cc40983028243063c05ed36d235621ac90d82cc809b029c231862b014e4bcc0268277049604dc102404d8c564bcc14b829b044202f405f804d0241094e4e786f70252094c4e184e50d4e1bd44e68615059217444e44253937e1bd437b89cd0252004c34389bd04a627142aa92a913820a7691c925084a727343438129137e4a4c03442358dee04a20dcc01313fd056e0ad81b88447193470a41e9998e08d20f1c157079903fe00680fe83bb0034111415f8d5a057a05ac0e9016903f630580fc82cf160c10640c38496030a033c6cb00cd000e0b38002837327444ed8333131505764e889b9065e276a0adc15b066a47aa0adcae1067a2eba069c48914a1022e069808a82af124c9d381e903c6503a0a9c4f902ad0356337867909ad022e1298abc80db0ea406a4033868e1bc4359829d05420d3403681a5066e117c37a83950da2054c3c0838d014e065c0ee82d50116056c1b2839d02b200cc071839082b718ec64882f3052a0494a6982e882a706941ca886d204d039622f84972662056c1cc406d869a0cdc1a386b30aaa01b495486f5053a05743e181530f0203920aec34d066e15541a380d90d664aa422f86f5053a0a8436892b902ba1e041c680a704f204740ee809b0116376414a8c91073905761ca80e5266233ea072c347072a1b44094815d0dde03920aec441204e2a640c1807881cb110415083950252060495c8cfb023212d49eb823501ca23740dc86110d7601e494c8b8280db15541a683372552117c37a829d05420e54359852523be057495c806d068e1e049eb8cfa853b0a741a5834704d10a7614e86f506962d6214ec34d02520cd430a839503060d2c59282c715f904a651c834d057627a4175817b04d60a7409489d901560af691f8877266d04a60948a39057a0aec0c087c3118d04a609482bb002627e418283b9030245cc4634305943e0e4c5048a39057627a41a589d902f60b1c0a3826b0f490af615d89e905d60af40bd42eb869628e215ec9c70d3e0a7215dc3471471045e08b86310c2a4cdc43988132d46192208bc6310d0e1854a2986870b861744a61847d07162bd437b8a32808720143e280a72d021a043bd40138086045c5228117057a1a1c8f788731026004a08bc6f100860af41e986310576185c1f486f708820d34013834b068e05ec175829d13de4c7c366811685d7009c68c89e9040e28ca08bc26b0fb500563cc8147071e0052048c617022e4b32034c34d004d010e37a801d8df21b5c14e801d147e581c50d401d947e0af436b829d2b5e210c44c861707a60aec42287d107e2213438587d9101218c41d5836d00860da42e8858f00d210942b884df09ea02445e18a31245a145c0e2845b0396007400f42df88821d9410642bd94220af437a8a0e85870d4c01342bd8576284498e88731026185c1a5817b0c6619242e88a0a857710bc50883e90dee207a155c2c323bd0a766588a36828b139435396a30b3e218c4098a3f2b5e2842084c109143e1bdc513410982122894502868723de21cc40995af144104ae30a91ef28c621cc32f8ad082131bd4513406f903a017a036c45f02ae51ec1e0404786fa092a00dc51102120aac14e806f003611440a283e90c2601b44828909186a2cec4f8828f0f7618cc2e8812b0ba6011c1ac8dd30b6a0f6415e82bb09d6565a036c145021201bc14e82ab08a2163c36585d110b62ca42e886cb0b1e114442d8bed0c661744365858f08a2216c309869525f247f46278b6310e621c415e82bb042a498440987ed0f22201416f864906de23e4036879f05d60cec8da8e1485d7197418284750d720baa182c5b5062a194214ec29d0557043c00d8511051e006c03781090b1e11443658bb1181655f4473880a853b01bc00d8109068630d4309829d0f76011c1ec8c0a853b1444147c9f1001a06ca037c01b16f604242288695139e01bc0878ba50c264a6c28a41c58d960f64182401b862e006c0e2800d1aed071618b8d5c8037063c0e2801b139e2674058c2c50656099c1908a350f51006e0e281090b2602c400d812b0c3a1d4c14e401b816204240c786f900362e62058c1c50b26042418b8511038e06940c780b105560b3c81241c5862e35740848317060e382c0a2862b031e163c3098309174a31b4162828f0e9a1e340e28509015a085464f8b6707b631ea147d21b233656fc14743098c26063c34a86db008e21ac2fa919b121e4baa058c3171c164d143a9880f016231b2155cb99196e184c1554307831e042437c8c2d003707bc00d4109971a042460a8a1b001a0cb45598bd12d56)) (q (ReplayFast.packedGroup 6 0xb1c35488230f521e9c3d59261100a21543a893bf0b421b04a2384590762085410b831305e631e409281f482f3080c100801b014e14f419b85f10c26174431386890b1e043c3678d5d031208245e8817916a647c43d48ad1095d05e6138961b269a05e410a85b90c5a1f4a104c201021e006c053853d066e081622384ae8407043c41e86f906163572100d19301e1079e7728e8f05ca3b220edcbe903b60d3453e41db97d2079c26f86f517ce1a1c0ed8bdf24a22f120f3cbe903ce0d2c59341e797d21bd45f3868703b62f7c0f38bc525262f642aa890717a5079e0ed8bdf03ce13ac5e68bc517d21bd45f3868703b62f7c9498d1917b24aa45dd41e78542071c0ed8bdf178a10cc068915f252e3c0a0edc6f717d1068e78981cd1d19065e08681bb037e39520c5c4f9090105f60be81aa82db004c500415588be086a0a2d331261904e63c887e9004d03660e180d904f104c60068252825704c45b341238bf20ada080ce9121820b9c88c40f5a302030c0dd8ec320be0a9c83740c39ea23d341538e8c8127020cb174073852a03d40c58941068e09d403986750652024c1a2811306864ae424885e70df60b3c99880c30736360c01340c381ce1bec1679331052a088433986671bb2048c06186b5025604e424d85890a060404015412b8256097c1e5815503ce3c12095c17d26b61dcc2df41238df60b3c99886b7024605f427c813c8247176c0b487c9158e0042049c34501ea0a5413a80730cea0ca433983470bce37740c589412662044c37d82cf0a4a4dc47ea80931dc6446473590db21e606f40ed40f584ea01cc1a3829b0bce0d1407a86fb01d619d419484a528e60bec0f883e304bd03d613a80730cea0d141a183290ce60d1c2f38ddd052a03ac2928123005a2d1c35a8027044e321c04192c30f9101ce039812b068e09d42f38ddd052a129407a91cb010e1becb179227168d03d625293fb06520174113866d010e05b2039c14502560d1c2f38ddd1bb20a5436a957f043e070c0398343068a4cc464885db014e04740d180a10df60b3c1b080f5004d05166ec8295028a10740c5c3430fcd05160a28b9b2afe070c36a80a7023a04ac1a385e70df63774abf8295043e01cc1a2818a80e7465c039851d2a19062e0d180a118c22b1c16787c8828b09d42f38cb9025604941a3829b0c220a5410a8ddd05ba1a4c37d94c3094a0cec91386db168e21c41138791010e0bb48e5936482570a546ec894105fa1074091c5db12820d1c2f380eb005a094ca619123022b0c3c4ee40eb859e1bea061d3c500c216fa03fc1a301421f2203ac48d08de59641cf4025838e0e8c17481ad031500160cb8025000a0452012c0051f9604ac012400580ea00147e58fad1e263a847ee820304a60b9c0918fb280eb001413e8ea11f960164193819f23963eb4040834300ea051442f4005928201647d6819f033a017c3398ea1068601d4002862b017e07548da80c304423f4c03f8ff50d7a3fb4392817d0a160d9a002c059276e00149fb40759fba3f2c7178295037a076c3f38fbe800b3eb454e8ea11f960d1c02c93b7010602140cf819d00be029c0758327064a01d44a38293000a4a9a0dbc1bd1f59065e0db8059033e0d0c071412b9fba0a041428fb31c5e4ecc7508123868605ec3f3812a822b01647e58fdd004a0a1471791d507c205440408fad05023ecc0db8ea11a5a080c19e91cb105a4ef41238525274a475c7df86f3054e4bba012cfad004a0d1c4ce40259fa601640db8ea11f963f746968203037a38bc0a891d5010a020c04093f707c2472c41692a7004a029c0d38247044a475c1008fbf04121bcc2d28122800b09f40898d2d052e04547e991e51f7e0afc3c38005024734b435b85e102463fd435e8fec800b16942d785b704123fd47f18005141905167e991cb28e6021c7f6822705fa08047df82090b4a1af4a408ff482570a9c7df405180a2361a08bc12b025201949d28117133504ae37b899c80cb019409592a9028a15344ce414580ca26740328129003e04ac1469631131e17544c94065840a1be40958205237a01940a2819725fa00941a1817b0c32301c15c8a3f2d461decae24145825645cc1088065028908460328a3f068605ec60382b905de2912102c12b00ca293a0cbc065044505160c08619148a28fc4ee89f10d1e0b1c6a54065803e58c4004801f2c6211841088129028a094c10286850d3608ac8b98197033e0192115c36906fe4b9496d822b10e60aec8c288210fe6462c5128a412b4a283a15dca2114162b7c51d422b86d24984419918504562882032d17307c211841fb80811c2601920cbc2050d36007cb18814504a61184108812922e606040cc80990212099c16283210f524984419822b032e0fda115c36906fe4b948c292db1416530c42c8a3a840b007c0a2963108c20844094917300120fe497492c523964b9496d93b51c26530c6ad41979c2636320a2c01f2c62118405382110252002497492c506d24b9400492db2172122c11594c3028a28845058a3b09ca57320a2c8f3075613942198a04825704ac09bca2f0dea28c2095ca310da22654343812b143a117c359813710e621ac930919b028a065c12989e51455065e22f81c3032e279c1609422828b0ccc19c89e70386094a09bd18b2562094c19983b2825728c437b8a0715aa) (q (ReplayFast.packedGroup 6 0x13c00081570036013c000855300c1013e2a58553034a0d0c00d80010aa60444027806182864cc438d404f8036152c2a980010456006c2a585530002044406580610aa255a4027802d0136073c095833b164504ae00d812a809f006c2a9854b034a000408883252ad2032c0b880610b02154451480f51f5a013c053812d15ca2d2a027c01b0aa6152c51480010222032cab480f51ca600f42bf90ab1f5a05ac2c087931b0a013c2538569298a11c483d85a904ae0d8a07ac1cd15b5018600d80010aa6152c088806101973b0c06580f52ad206ec0de8e8d1452383207ad3310441032e76181431d624cc447240618aa2152c0688061030a31c2030c01b0aa60004088854b00c2032c9988143034a531451483252ad21a741b182a720be07347df40cb803600042a981110a961c6c0d29445064e00b407a823d0fce1672030c01b0002154c2bf854b08e2032c1f48061200e48240db82270ed506de00d854b0aa651140d280010b0242940b88111266228a4ab488d1064a0d8c0e982a70d6a091482f4061803611c406583e90aa60004088857f0a9607340309331028628a4ab481b71c5d05c666382da80c34c3424e802d00c2234c680871a8197006c06580d10b0215fc00085530a96129c2b4817103da07341128ce906ea3fa4115cc61044f34040164225803600042a9857f207e01f47f64171a14a42ac674817102d63ce49988fac8447055c0a142219a02212a10fc41f1559085e2a88553155a0f6428b880f10ea084697c8aca84132bb410486f715cd0826576834d15c610cc524820910ea1c2c921898a8413006c99b8aea840f47bc43988130fba185421994631c72197c4764205802627ca101c09b00e508060c78a9110d647bc32a8657269e14520fac18503e9076602a81ef211500d601a802f023a010202fca290226026c3398abb105a1294040805f02a106ce55f8105820a062655186870c2a1b644398813155a10d456541058d0e185436c8871100a21cc9308a83081604145598d770312009a082c4610a6a2b2ca4281052d01062634386150db221c43c887ed10e620cc3f48a6f014e0b441a18a672c9e2b343c78ab9056a567a08cd1f10f5a51ba088d2b902ad043e2018d26818f043c063854b28760b3ca8681530222137c2408589023202da0bcc6f70df2316a08cc2cf0dee458c08c8bbf0d521be462d86150592191c8884119885e12bc0cd8aad0f924e9c01641118a96119c3c184d50a0e097a087c54b0555031e08782cf018d043e16781d9287d031e2a5943b287e4f5c69091f8818b17440ed40b3814e574a03ed219266204648fc807d005902c66158390815b006c37d40978036151400f8542803b045c4c8401b8dea025c00e801a812f1be408780b1012e0e5c0d286f503660e5405683a281631bd404b8337021e30a436680ad003617745f18ca51b620f54659834916b647c413582990f5102b604b86f5021e1be461480ad04da108a056c337072e06941d74097812e09f400d83e9016610dc0bc80ad016215a422040b19cf2434406380c50106372a056c01b07d20b7c372801b086e025c0598179015a09f437a83e9021e1b3c0588189045e18b461781111951062600d8437012e02cc13e86f5021e39bc7318331046e30843a78349152902c600d8437012e02cc13e86f507d2043c29b82011cde0cc40584179803610dc04b80b304fa15a41f481790312080c29b82011cc6006c1f482de8407080c2208e7884074784885418982f2006c21b809705720a040c44201a3aa47846978a988313006c04b80b304fa1bd41f4810f0522510c14183491aee07bc72591e1210905e6087801b0dea025c0bc8201086e02cc1f4828104fa062406391e10b4644ca100c4370166189411d88450fa21dd4aef83f1184217d4b3c4189842a0a043be8e731cee168ca9741798ba232a461795c30221025e0bc8097040502b630b8200812f23c4314801b086e185c37a810f012e586c9a68349042a02b40c482018d1217443e996570bda15d20c4cca90e9e2b2a04bc617012e32a461781db16c20624135863304a1025e21b861704022ec45ee8b290d960f5404b42018ba210dc30b8c070c922114426880923121f443858207040a2d5c1008b4a840f302c3938c20840b081c1358d4318e1080e00d81790c5210dc37a810f040a080c34496070ba230543e982152c362d4c1038c64840b18c425742039822324a0bcc6f5021e2bec0bc8255161905e608786f515f6006c21b856907d205e45888b0904020a320bcc53708c25894220879281633054b038c2e80371bd400d8c57274a006c0588c93019a076a058c01b021e30ba00dc10f01621bd45fe86f9021e05e461086cb1852006c9d28c1524721144aff8208803730844f8828f0036003402a853f034a410a0bcc6f9021e20f418589f081631bd408786d702f20b5c1018b81001a2a8c0c180b115fe08140d286f918a201541394205821e23c4983420382f2184c2e886d705ae043c1018c4b260e23c46e2853715fe06041338331177e1aa441180430f4d080e37c86d702f20b5c6288c3f040358fc68695ae83eb07bc8044179a74a080c0bc82010036029c29e8337021e357410281f48413174434491f318fe194c42e82c1042a1facae782f883eb062400d86130ba21b34344858f125e2c345e882670662) (ReplayFast.packedGroup 6 0xe540848813069608ac319834702d6097406281d32552044430b84370c92174407640c5869608ac1358227018a0252084c1090dee0e52084c10908660252084c109068e05aa084c109062e1ea41a5822b004e022c8f8822682130d2c115826b0d9a15a440d856d09be585491c824303621554a2692a90716044404a84411bd620e2062c0270382350a05dcab9012a2b2c347861528ce06ca04acaad068e2ab41a58a5914ea08bc04a8687150e0efc1174095950e07dc11740719632265c11c40698ad2031c32c4015802a0422021cd35216100760b8804d0d0e010c4ce82a104ce4ac4435919b23ea277200ac015003a010c00a96a3002a05c40268253025e21c44028094807718ac9798071007500760268015133a27741278170802b08d400a8221002a185435384e5018a0b2200ac04d058e005430a834b02f61a1c00e8900802b0d2c1a68027009a05ec37b812900d218cc13586af058e07b40dc843301a2005449e8943042e0604116863b0d6217048b9838b043e109c3fc91a080d304dc128811907b207b2026c04d046a27c2026c04d0026277a026c9e1110e1a1c02689e700d24a4c0134069869a27c2026c04d07c2221c34389f10ad207ec29a829d13c5007610981290156094c0538069003a20944f089e7043a01361198108803b061c199801d030e01a402681990d0e02ac12980a703ae05ec05d821d0f860b040c091ef247a469a05dc213025201a405d804d02121e142ea8a16809b061c03480650156094c10981290176057429a9631001201320aec6870c2a28aca2895ae8177061c0558253140e09bc29a85592c62009c502815d13a901a610981290d0e1854055825323de21ac90d81b5038a09bc0558253042604a434391ef10d6486c0da8615038a0ccc8cd8871100a061c05381170c56282c23c80bb021208540aa961b058205ec9a88068838b486c1ec922d0a2e197c18c81c4836b1444053882513c209fc0da810902aa278a109c29f030e0ccc00e86f70156010c129401d8412033400e4199966e03c20c3c01303720814343816d23de21cc40982352b5e27ea021c043147d0576253814709ca00240578186823f34ecacf40ab85ba0264055832f02ba2bdc136819905ba1ac400981010c562784149834d0dee009c094927913ce07f46b2811f04250a4e4f08109046a08ce2ea89ea8157057410b888704da0d341a58027044205ec06682f504d6087c3d380ab030209448b981b882bb0b7414982dd04da1a34a99834b02f608cc0ae4293861e057203ec02500fa1f2213ec0a706b501ae30a806a81af035c3e4425b826a009a0fbc335004d069e14980f081f307bc0fb4043aae603e405682cf2d4605c430d868f1aba010c61140f9ad460b7413e81710c361a3c44c8897062e0d0c16889dd02f61aa431981a70ef6085442388710ca6238c3e9864b0dba05dc12d83b501f21ed419f42b185aa3792080cbfd02020ac200ac2330c6e0052080cbef056a0904272892d02010ad637b81010d0e0ad45fa834d150a2fdc9498bee856b277c1a68a8502021a1c8f788750e16031c5fb8079248509fe22b922d10161fdc13f939d102a2b5a158c6f717ed034e1db80268037551c00d400f801e034a0a1c1c72662050a155c1e328d202d2037c2d100dd01d61d390268037006c03a40eb803603aa07fc01b01fd0a8600d936e8537006c97e415b8036056a045c01b0115057600d815c8373006c0dc40d38036034a14cc01b1051026600d80988527006c158425d80360972148c01b1069033e00d80ce808b006c022428f8036382a146c01b0a4d0a0e00d838c8503006c5c1427980360f0a139c01b0f0109c600d8b0684db006c3dd425580365962128c01b2b29092600d85f2848b006c65e424380362ada11dc01b181108be00d8aaa8457006c532422780362a02112c01b1335088600d89da843f006c50c4217803629020f6c01b141d078e00d854283a7006c55e41b78036325a0d8c01b156106b600d8b9682eb006c5674171803629120b7c01b184d05ae00d8a9282c7006c5b3414f803631ea0a5c01b18b504fe00d8b1c825b006c2a4412b803630f2088c01b1541040600d8bfa81ef006c58740ed80362b22074c01b1479032e00d8c62816b006c2a2407b9caa38c40e48e4080db1c6c0b1802c80c31b4c08e81a10a360eb2027cd8d0a36008200cc01b0485000e08082e08003152c2a98551009e2afc00d8553000206040278551042e2b3a000c01b0006013c2c085510002154c0ab8ec3214a00647d684cf043e427200cc01b000600042c090a50afe42ac1da81571d8603b4803855302e2013c253856902d600644408249213a1d1423884cd09921c6c83d86bd279e42cc828816f048e04fa001c01b009e16042bf80010aa6129c2b480610362078c38d9039207e03b499883b502ea3e6405a875d00061cfc0a78311203d0066036801900f5018600d85530002055c02785810afe15442a584a70ad203a406584cf266201840a583dd01ee087c75840f7803606b4746841f154e2aac5d187de8197006c2538553000215fc2c0804f01d23f74229902501ee15a406540e982ae15a41ba915d1dfa1b140ba80e926623fa4065c949110101860ab84a7099e4cc40a586c50752032c0d68f8100c23a32065c3a9207e3ac4030c17509ee01b4401404f8036)))) (q (q (ReplayFast.packedGroup 6 0x1161a283472afe48244a08113145200ec03980b902d9008ea0388710fda012a00dc34d00120d1c00d80b30031006e3788027068e1b4400c81a504fa11ca00cc0d3003628540d280ab0032146c0228287073651ec8e59473298a1bc401187930c8e0d84045801b01a6044c60e947b004e0264ab440719c5607347044023810216048e0817d01fa008a022c0190de20112003cd45000e37c402ac1bb0345001e00387c10c8e1c32022c01b01a64e9c25a81a50a36009c14895688033034c00d80ab004e01541f384b5274e33ec08681bb0f92027416790d5008a0064853405580e2034c00d8055015501c605580710f35011602281ac8117529c14a407181a6006c50a802728f6472c67d80872c5e026202acc1d0226044200dc0d3004e006c02a947b00ea01c405593a70116124a02ac01b0156034c013871b059e076405580d3004e02c40c180550745022e1678054803702ac06980270036022c1d1805501a602ac00d802701160e8c37b80b98ac600042b3408b804e060c0c2808b06762dd200dc0ab00360a4437b8054816301140b7401b81621b4caa580ab01a602e49d3801b078902e605580d3004a009a058c0d30156009c05c80bd051a09540588101a74e0f1205ec0d3004e02e4055806b859e1c6a022c0450156034c013806b02022e4c34980bc820302ac02a833725521a1c055806b020a034c013834b02022dfc58f862125bd0406162877108a901ae0828033008a02ac0698c1b16ee305c3498055066e4aa4080929f10e21e5c035410581a602ac5cc8693004e30a405ec2c5030611542f5831e80d7009c1568bac808b011413981050066034c0558027030a18549b6886b24362ecc28a8c170caa04d2022c0ab01a6009c0f78511034a0614022833b1ffd011605580d3004e01140f78185017a01ac5b840458156034c013868725260112082c0ab01a614440d28027020a30a402a81f4820b034c01380ab051e0482055c0ab020a1bdc0268253058a034c14881710d26185418692e2820b0314055c015020a119c129804d023e05c42aa86b3069605ec34680ab0c6621243d487a7106620143ab821705ea088208fc1050252013412982c501a6009c349832f0c2a4cb434f887310e221ac40987912336258c08f889900262844500843319c20f2412c813122e6286c928821909d213b40f99405291d04c630a804d03024b8a08fc253009a1a7c1a5817a820b094c02680d3004e041408f832f265a1a7c435817b2436466c166834b1461047e0698027009a069412982510156409a082ccc101a7034c0068131009a0cbc1a6817081a70d34006817102621a4c006804d069227741df817a818b031c00a4095804e0d141a48053003a0a6c0568069018a08dc04a86870dba21ac90d919b0b8a1cb2062c0eb21fd02ee15c833104d1025609f82b902c5014e1a6802781a61bdc0628189018a02ec02980d30a76009c0628001159608444399261012a0da49df409589f24b5c0f8849d014e07fa029c053018a2acc5378a83266e04e44384053818a041406282dd15662afc228933710e6204c45b86c910e2014c566886b24361fb40538d7705a2047c55c8077030255f404a40d3815a0d1c0698395018a1a1c01381dd266e21c40ae834b02920bd4538869f14ad0526062933710e220141ab948502910576062834714d229ac1df834b14a905260628615068e2a3c9aa834b14c1034e0698149068e0e54062861506960254013933710ea1c2c56e8a8914ee0edc52d40d382920d1c1ca80c50c2a0574069834b012a10cc318815f1516297401383b714f1057e35983470da2185405387c30166047499b8873102619242e195a1195e4cc49d7871e81a70d1c06280950696057c1b580d282bf0d04062415d818a1a1c8f7886b243605740b540d3818a185453180d315ed05760a486b3018a1a1c0538395089a086c169815d0c760d2ca3a809507162bd20aec149072a0314343809506960dac1038a628293031434383950c2a1b2454188bb116e06cc205933710e621c44198813100a05742538175159a31043e3894d06d657645a2814902be1924118817705fe13cc21d91af26a607443884175950603140d9840b02ba4cdc34386150d6a05d448b844d0386096c54a4175818a06cc99b886b2436198c0b5d22d012905761ca80c5266e21c440287f70d0e2ae427284570e72252c18084b0806b1b4c01a413788ca0ac2008c8530021042e0e382e881ff042c4af40b9838e02e207ec6e9015902964a0835481473b847e781cd20ed027667d80419faa0b8c086402983be4ae2010c24b0921003e9d38075001e0f1200dc2cf001e4cc400d8075072a008494080410531003e0ae93a7026e0b3c01480a3013a003a051c279014603fa014d3a71bba376414c818d0c560292007c15d274e04dc1678029053237740074029a74e04dc0ae82cf0052003e141800f014707bc6124041880a08a2014d3a71bba3764157818d092218ac07e80a3005201040f1409da74e030416881e3016a0ca424a85ff045202720aed3a7092604de050811303420d0c4b34111a74e028401682cf02221e6a097c0a1022606841a792b88233073c0f280d88223015428d81ce8187460406182e31dc6436c15390f28213040419a814a81cf35bc8d180e6818b03140ba40eda4320012062c6f10dee) (ReplayFast.packedGroup 6 0x3184013803f128e475c008403f8c8e15fc05186bd06f207e201bc1e1005e098c00085a300624f7c20992e50bb64f141e392d9276a1704a0f91ca80630f9c0018150805f098c00081e1004e00b4aab86f70b0215fc0178d25000605446438edd0062168c6a2402f805a026c0f08037035200640ce80b88053004c2e1854d0052041c63281b7266e47ec17840298b8600a430a86910db221c440280130a9615348bd8241012231ba014c0130b02098c2a5854d02f2053c21780cf22b9004e0638029005e001400993a7002a30740898039859e00b2017c069005e030400a40298072009c16780290f9100e6014802f03d500a60149219000900be034819b018900a60348345002900965a18bb880471bdc0298023066e00940148337088e0f6421986c3043d00a619b80250196114491c92a503d900960c786150d0e4a4c3a581351405008e1a381a701e203345e080f10d161bdc91c9251066d00860d28004803f009c83d801f1dc600a441d901f03923f4a00fc0270396073480f92191fa5005e06c8018801f0b3c0ab4005800a005c36a867b0032003c17b8015266202dc06a400f802e003c16d4017800a007c10680170086009a00fc017004e00142c2839102160494989871b016d005e0138017266200840024017a74e007c01280050046006410680170dee0072012c02506864a5a012c01f274e001412f8023878a02da00fc005004e007c010c2cf08e5007e00f80052626097a00fc01f00320084002816708e6009a00fc005001e007c2c593a7002e005416882290bfe0ca2010c3431075007e00780a7004e0d6c239400f859e0016002802f03c602d401580250042007c00c800f00464cc408080a7032605840ac9277010e0df4047402f8056003c9988027002e4e9c021402b803e00640538023001e00940c98021266200140138129005635f4021801500324cc41c284bf05ed00ae00a8019014e02d40f1809708be128431582ab05460ffc6ec8038804b007c00c80a7004e19d43398025008600ac00a821b01d500ae3398021003e0064053800f2662001415583c4804b003c00f9331274e0f1433986750032029c00a821b0159008600f8019014e003c011835a803f0d1c0079331000a009c1a18021003e078c38d8043274e444489c80731cfa0a144ce4021801e0014013811b262620ec19481ab004a09d404b401f804e0d0c0079331000a250400f802b0006020c0708025012e010a00fc05d001e008c99880050cda0b641ad814501fe02d4155837d00420f1400f402b8686003c9988941068e0ca4001820b001e4cc40139523004a094c0bd804b03cd008e36a80050e62231c6a6400f804600ac00c8137000a009c017803f004e0e449d38133001e18ac6ee8dd9045200e201fc731005600140138129118e0e8a007c02707224e9c03d8075001e0a1408b4039882a011c081402f816a11ca015c6d5000a009c1c893a7001e01cc04b84728047001401381e308e5001636980270182001400a8023001e0e42011c005018202bc00c4005818200643e180ac8007103c0118003001a009c0028073274e00ac106807c80570034013802528e60b3c38e40058046000c0068001005e486401582630b0215fc0028023000600340138edd06ee0d1c006802700a255a40ca82570072015479c90ab1f5a00fc17183b51a82051c5c840399ef606ec85240318c8e028c35e915c800b160401782630046003413a84a52396044c04080a9000a12649da9199276e24c2002c02f0046472c0408087022609d4252857f04c60014b17809b035e4eda002c001005e008c00680310afe09d425282630936472c0408089005616041bb9219004e00e45a380412a92083c9e280051dba00446f881cd01e5010613a8491070500c601191cb010e09d4252805f054a00c4b17402f8002098c011800d004e09d4194811b044500ae1318023001a4e9c249801386864ae2001c345068600bc071834704ea000c248816c800701140178345068e0d0c0bd8027081e008c12982750006020c043885f23f2472c3f38261013a16040154003808a00bc1a2840f0006031c90c8347068605ec013802304a609d400984a52396020442f809f0fce16049da802b822a0124051835f0c8e1b7a009c0c7243206741a1817b004e008c129809d0152004c015820513a60904068830f028e3a62015c02304a602742bf817f0b020ddc0b282cf068e15a413a862b017e466414b802b0776016c3f383a5074209341599253007e045459e4003868a0d0c5a3823d008a28a4680817b004e008c129800300822c4a001c023081e0d141a180451452000a015c02b0afe05fa001c2630005011601783450686103c9fd804500464e9c04980da805f0d141a1840f004600c401793a72c5e020c070402f868600bc022c34300460b3c01381430007094c02287e7000500be017803102f6008c12982030142026c131962f052a021c3f3813b0185012e0688a10808b094c061817a80470b441a28941266201140138347015a03ac06380230492012c2e8877b108e21c497c814b086a053a025c1db000a051c6504023868a55fc1a18347015a01140ce806f0ce603ac95c82af011a16041bb857f018e1adc4a387e712824cc4092819f014e06bc0ea80c90b5e0da40258c931942091427186150045012e07585d10021)) (q (ReplayFast.packedGroup 5 0x2416787c9003700240018325002209ea00bc09b003256440d44009815a1bc4207800900660012005c03b01290026056834d0016009405680170696006c86a86d10032029c00480270042147437786eb023a07a43088405025a018c1c48d83005633ec7ea80bb2a8e3314072815b029a03e435d8af115a64b7c07b4025815a0094417401b815a00241a6802703de429a00bc0ad00160d3405086d100320084097851d0231002e0198035004e331c00b802d02264cc405683470036006400581a5183a029c01287c90f261bb437485211c26110407d93bd0596257a00bc035198e4e9c01380ad068e0f9c25a80170dd21f2201ac033000a1bc40564033869a02b2018d569004d005e00c80a700d90026056803100660d3420486f1000a06940048441002e4e9c60e811312ed005e1a680050066006419b81a508c2486436886eb002e33ec015809b198a0a0a018c337015a0d3437892a9004100be00a8271067a0cc411d402b804e005408c809b01421da2012c42b004a00242aa86b307c20d1cb188019014e00d4019961d070e00ac240834d0032029c00a8027183a34949eb819700c100ae2aa86b307c20d1c00c80a7006a0054b0e8387273e53f41a68b5d004e34940f78e55037e013a004c6f1001200949548015066e10cc235834d004e07bc8564025805610dc012802b086e10cc095933710d6466c1a38079002a237c029402b868e01e4140834d004e00544a883350fc65aaa011c0ed00b100762a78012802b061c00e8347002a01343688031005e029c01586ed0aaa008c0aa82c105a60b5401b82890636045a01bc02f003a0d1c00a80a7009a00ac2aa802302aa0b4c0c382d500ae1b442ad80270dda00c40bd820100ca275c3158103160a09dc61d8a2c805700741a386f7006e0d340d2802a806f00741a3804d002a1acc1a5817b04d6061c018802f014e35940fe818105820af4191401d806e0054017834302f602b4001899d057200c43438569003a27740138a27028e226444b80af0c2a3e844a38fc31a3e08543f383111f6a0bfc01f80671f9228c42bf8012807f05cc13282b90d7a139c2b99253108a03bc3ba828a806f00dc00ec1c7005e00740018094806f009c01780a701d600dc026882500060d0c0bd89dd133a0aa415c8a4300ee029463095231db900de0178317003900c60188015009a05c41a686f100420884066821f070e06e2018c34702e100be00c800304a600bc00c8347133a2c6c51f402f84a60894074884f0441004613181e10b02004405093a71262168c06e401183c200bc6308263004e3b7401781e104c600dc49880310102472c1f3800306ee) (q (ReplayFast.packedGroup 4 0x7aca7e84f925ae043c12f40038002003c0044001800e002416785690226000432c9219004e000c009807e8007002437b85690002196400580030171002e004856900021964003811300363492001c521000e044c00486f70ad2000432c8581198e0b3c498800b0006326414a8019183a0d540918191048d002e0048569000219640138581059e1e4c008801706864ae490c801d0016394c07a8e0c803b00242bf85690002196490c8169004e16041678793002224c40148471002e0d0c95c839b01ce00f400e81bd050a008c00f80512156082412b81470b51007600485690002196490c82cf0061005e0048569000219640139219000e044c1678c1d2ad2002437b8109085e00ba005c0711c9500060038c610012001c0c58001018e044c167825f002e00340a9813d0016049a00bc0090002001c0c5825f059e005a005c1c7068a08fc005401781ae009a003c009003a001c00980250041001e019801d004e005c00482cf0b0200042bf9219004a00640d29591014e148c1fc91550056026c6928ded2a56001a012c033002e0024167800302a200b200ec009003a003401583450066026c012403380d60022015c0390011005e00482cf005a0024167871b0012026c00b800d003a0d14012c23f0351005e0428083010235ec01391f9002e) (ReplayFast.packedGroup 1 0x2a00040038009059e000c06f85f70446009a001c009059e00042498007000a00340a080a70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32703 : (runProg 6 (evenMask 217) (s32703,get4 s32703 0) p32703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h56 h60 h63 h64 h78 h91 h95 h96 h103 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32703 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R Z7300 u80 80),(R u1 Z4 1)⟩,⟨Z811,(R (R Z4848 u63 63) u78 78),Z811,Z811⟩,⟨Z1962,(R Z5533 u103 103),Z1962,Z1962⟩,⟨(R u117 Z2742 117),(R Z6702 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z168 68),(R Z3987 u78 78),(R (R Z7445 u80 80) u94 94),(R u68 Z168 68)⟩,⟨Z1087,(R Z4964 u91 91),Z1087,Z1087⟩,⟨Z2163,(R Z5762 u114 114),Z2163,Z2163⟩,⟨(R u121 Z2944 121),(R Z6886 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z4395,(R (R (R Z7649 u47 47) u88 88) u94 94),(R (R Z384 u80 80) u88 88)⟩,⟨Z1344,(R Z5138 u103 103),Z1344,Z1344⟩,⟨Z2275,Z6114,Z2275,Z2275⟩,⟨Z3321,(R Z7027 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z599,(R Z4746 u78 78),Z599,Z599⟩,⟨Z1760,(R Z5362 u63 63),Z1760,Z1760⟩,⟨(R u128 Z2488 128),Z6394,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3543,(R Z7163 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3775,(R Z7356 u94 94),(R u65 Z21 65)⟩,⟨Z901,(R (R Z4870 u78 78) u114 114),Z901,Z901⟩,⟨(R Z1998 u47 47),(R Z5565 u63 63),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2761 53),(R Z6745 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4058,(R Z7472 u80 80),(R u65 Z212 65)⟩,⟨Z1129,Z5000,Z1129,Z1129⟩,⟨Z2186,(R (R Z5806 u63 63) u114 114),Z2186,Z2186⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z6913 u46 46),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4548 u103 103),(R (R Z7728 u46 46) u92 92),(R u65 Z431 65)⟩,⟨Z1472,Z5206,Z1472,Z1472⟩,⟨Z2334,(R Z6190 u92 92),Z2334,Z2334⟩,⟨Z3375,Z7062,Z3375,Z3375⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4769 u78 78) u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1816 u103 103),Z5410,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2582,(R Z6471 u88 88),Z2582,Z2582⟩,⟨Z3586,(R (R Z7190 u80 80) u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R Z7389 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z967 u91 91),(R Z4896 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5665,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6776 u47 47),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z275 u78 78),Z4162,(R (R Z7518 u46 46) u92 92),(R Z275 u78 78)⟩,⟨Z1235,(R Z5036 u114 114),Z1235,Z1235⟩,⟨Z2222,Z5923,Z2222,Z2222⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6940 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z492 u78 78),Z4622,(R Z7800 u47 47),(R Z492 u78 78)⟩,⟨(R Z1526 u32 32),Z5251,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2396 u78 78),Z6266,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3424,Z7087,Z3424,Z3424⟩⟩,⟨⟨(R Z674 u46 46),(R Z4789 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u68 Z1854 68),(R (R Z5456 u91 91) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,(R Z6550 u94 94),Z2665,Z2665⟩,⟨Z3637,Z7225,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3861,(R (R Z7420 u47 47) u80 80),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R Z4931 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2115 121),(R Z5710 u103 103),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2927 57),(R (R Z6819 u88 88) u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4290 u114 114),(R Z7592 u94 94),(R Z332 u103 103)⟩,⟨Z1299,(R Z5088 u91 91),Z1299,Z1299⟩,⟨Z2243,Z6038,Z2243,Z2243⟩,⟨(R Z3183 u46 46),(R Z6986 u92 92),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4692 u63 63) u114 114),Z7835,(R Z545 u91 91)⟩,⟨(R u65 Z1698 65),(R (R Z5302 u63 63) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2450,(R Z6329 u80 80),Z2450,Z2450⟩,⟨Z3471,(R Z7129 u94 94),Z3471,Z3471⟩⟩,⟨⟨(R u95 Z747 95),(R (R Z4815 u78 78) u103 103),(R u95 Z747 95),(R u95 Z747 95)⟩,⟨(R u117 Z1905 117),(R Z5492 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6653,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3691,(R Z7255 u94 94),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R (R Z7304 u47 47) u80 80),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),(R (R Z4852 u78 78) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1966,(R Z5540 u103 103),Z1966,Z1966⟩,⟨(R u117 Z2748 117),(R Z6721 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4008 u78 78) u103 103),(R (R (R Z7449 u46 46) u80 80) u94 94),(R u68 Z172 68)⟩,⟨Z1098,Z4970,Z1098,Z1098⟩,⟨Z2173,Z5769,Z2173,Z2173⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6895,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4419 u63 63),(R Z7671 u88 88),(R u1 Z395 1)⟩,⟨(R Z1364 u31 31),(R (R Z5147 u63 63) u103 103),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2291 u124 124),(R Z6130 u94 94),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3333,(R Z7034 u47 47),Z3333,Z3333⟩⟩,⟨⟨Z609,(R Z4752 u78 78),Z609,Z609⟩,⟨(R Z1764 u114 114),Z5373,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u128 Z2497 128),Z6418,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3548,(R Z7170 u47 47),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,(R Z7360 u94 94),(R u65 Z25 65)⟩,⟨(R Z915 u114 114),(R Z4876 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z2003 u47 47),(R Z5571 u63 63),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2788 117),(R Z6752 u88 88),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4080 u103 103),(R Z7477 u80 80),(R u65 Z219 65)⟩,⟨(R Z1151 u31 31),(R Z5005 u103 103),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2191,(R (R Z5827 u63 63) u114 114),Z2191,Z2191⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z6921 u92 92),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z453,Z4563,(R (R Z7745 u47 47) u94 94),Z453⟩,⟨(R Z1498 u94 94),(R (R Z5221 u63 63) u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2345,Z6214,Z2345,Z2345⟩,⟨Z3382,(R Z7068 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z650 u78 78),(R Z4774 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u4 Z1825 4),(R Z5421 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,(R (R Z6493 u92 92) u94 94),Z2634,Z2634⟩,⟨Z3594,(R Z7196 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,(R (R Z7400 u80 80) u92 92),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R Z4906 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5679 u63 63),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R u56 Z2880 56) u64 64),(R (R Z6782 u80 80) u92 92),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨Z281,Z4190,(R (R Z7527 u46 46) u94 94),Z281⟩,⟨(R u57 Z1250 57),(R Z5045 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2226,Z5974,Z2226,Z2226⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6956 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z514,(R Z4652 u114 114),Z7810,Z514⟩,⟨(R u96 (R u95 Z1587 95) 96),(R Z5266 u103 103),(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,⟨(R Z2400 u78 78),(R Z6278 u46 46),(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3430,(R Z7096 u92 92),Z3430,Z3430⟩⟩,⟨⟨Z706,(R (R Z4793 u78 78) u114 114),Z706,Z706⟩,⟨(R u68 Z1862 68),(R (R (R Z5463 u63 63) u91 91) u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2669,(R Z6562 u94 94),Z2669,Z2669⟩,⟨Z3645,(R Z7233 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3868,(R (R Z7426 u80 80) u88 88),(R u4 Z155 4)⟩,⟨(R u53 Z1036 53),(R Z4937 u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2123 121),(R (R Z5719 u103 103) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R (R Z6829 u92 92) u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4311 u63 63),Z7621,(R u4 Z339 4)⟩,⟨Z1310,(R (R Z5096 u91 91) u114 114),Z1310,Z1310⟩,⟨Z2253,(R Z6054 u88 88),Z2253,Z2253⟩,⟨(R u128 Z3243 128),(R Z6995 u94 94),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4708 u63 63),(R (R Z7843 u46 46) u47 47),(R u4 Z554 4)⟩,⟨Z1712,(R Z5318 u91 91),Z1712,Z1712⟩,⟨Z2454,(R (R Z6336 u46 46) u80 80),Z2454,Z2454⟩,⟨Z3495,(R (R Z7133 u46 46) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u95 Z751 95),(R Z4819 u78 78),(R u95 Z751 95),(R u95 Z751 95)⟩,⟨Z1924,(R (R (R Z5498 u63 63) u91 91) u114 114),Z1924,Z1924⟩,⟨(R u53 Z2724 53),(R Z6659 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3707,(R Z7279 u46 46),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,Z7326,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4858 u63 63) u78 78) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1971,Z5546,Z1971,Z1971⟩,⟨Z2753,(R Z6733 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z176 1),(R Z4031 u78 78),(R Z7462 u80 80),(R u1 Z176 1)⟩,⟨Z1108,Z4974,Z1108,Z1108⟩,⟨Z2177,(R Z5777 u114 114),Z2177,Z2177⟩,⟨(R u57 Z2952 57),Z6899,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4510 u63 63),(R (R (R Z7682 u46 46) u47 47) u88 88),(R u65 Z415 65)⟩,⟨(R u60 Z1403 60),(R Z5171 u63 63),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2295,(R Z6154 u46 46),Z2295,Z2295⟩,⟨Z3351,Z7047,Z3351,Z3351⟩⟩,⟨⟨Z620,(R Z4758 u78 78),Z620,Z620⟩,⟨Z1787,(R Z5389 u63 63),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6434 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3566,(R Z7177 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R Z7379 u46 46),(R u65 Z29 65)⟩,⟨Z932,(R (R Z4882 u63 63) u78 78),Z932,Z932⟩,⟨(R u56 Z2036 56),Z5579,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z6761 u47 47),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z243,(R Z4100 u114 114),(R (R (R Z7483 u46 46) u47 47) u80 80),Z243⟩,⟨(R u95 Z1172 95),Z5019,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R Z2212 u47 47),(R Z5841 u114 114),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3036 121),(R Z6928 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z464,(R Z4588 u63 63),(R (R Z7756 u47 47) u94 94),Z464⟩,⟨Z1508,Z5226,Z1508,Z1508⟩,⟨Z2376,Z6226,Z2376,Z2376⟩,⟨Z3390,(R Z7074 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z655,(R (R Z4778 u78 78) u114 114),Z655,Z655⟩,⟨(R u4 Z1833 4),(R (R Z5430 u63 63) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2647,(R Z6510 u92 92),Z2647,Z2647⟩,⟨Z3601,(R Z7200 u80 80),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,(R (R Z7407 u46 46) u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),Z4919,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2089 57),(R Z5692 u63 63),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2914 57),(R Z6788 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z301,Z4234,(R Z7553 u46 46),Z301⟩,⟨(R u121 Z1268 121),Z5063,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,(R Z5990 u94 94),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6966,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z520,(R Z4672 u63 63),Z7821,Z520⟩,⟨(R u95 Z1595 95),Z5275,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2433,(R Z6294 u80 80),Z2433,Z2433⟩,⟨Z3456,(R (R Z7114 u46 46) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),(R (R Z4799 u78 78) u91 91),(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨Z1871,(R (R Z5472 u63 63) u91 91),Z1871,Z1871⟩,⟨(R u60 (R u56 Z2677 56) 60),(R Z6614 u46 46),(R u60 (R u56 Z2677 56) 60),(R u60 (R u56 Z2677 56) 60)⟩,⟨Z3672,(R Z7243 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R (R (R Z7431 u47 47) u80 80) u88 88),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),(R Z4952 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2136,(R (R Z5731 u63 63) u103 103),Z2136,Z2136⟩,⟨(R u121 Z2936 121),(R Z6843 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4361 u91 91),(R (R Z7637 u88 88) u92 92),(R u4 Z346 4)⟩,⟨Z1334,Z5106,Z1334,Z1334⟩,⟨(R u60 Z2258 60),Z6077,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u128 (R u95 Z3247 95) 128),(R Z6999 u94 94),(R u128 (R u95 Z3247 95) 128),(R u128 (R u95 Z3247 95) 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4732 u63 63),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1723,(R Z5329 u103 103),Z1723,Z1723⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6354 u88 88),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3505,Z7146,Z3505,Z3505⟩⟩,⟨⟨Z765,(R (R Z4825 u63 63) u78 78),Z765,Z765⟩,⟨(R Z1948 u46 46),Z5522,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2731 53),(R Z6673 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3713,Z7285,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R (R Z7340 u47 47) u88 88),(R u1 Z16 1)⟩,⟨Z882,(R Z4866 u78 78),Z882,Z882⟩,⟨Z1975,(R Z5558 u63 63),Z1975,Z1975⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6738 u94 94),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4047 u63 63) u78 78),(R Z7466 u80 80),(R u65 Z202 65)⟩,⟨(R Z1125 u88 88),Z4992,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2182,Z5794,Z2182,Z2182⟩,⟨(R u57 Z2956 57),(R Z6906 u92 92),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4528 u103 103),(R (R (R Z7693 u46 46) u92 92) u94 94),(R u65 Z424 65)⟩,⟨Z1455,(R (R Z5182 u63 63) u114 114),Z1455,Z1455⟩,⟨(R Z2320 u46 46),Z6170,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3357,Z7054,Z3357,Z3357⟩⟩,⟨⟨Z640,(R (R Z4762 u78 78) u114 114),Z640,Z640⟩,⟨Z1805,(R Z5402 u63 63),Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6456 u88 88) u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3577,(R Z7184 u46 46),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R Z7384 u46 46),(R u65 Z33 65)⟩,⟨Z941,(R (R Z4888 u63 63) u78 78),Z941,Z941⟩,⟨(R u56 Z2046 56),(R Z5654 u103 103),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u53 Z2822 53),(R Z6769 u94 94),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z254,(R Z4118 u63 63),(R (R Z7502 u88 88) u94 94),Z254⟩,⟨(R u56 Z1186 56),(R Z5028 u63 63),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2217,(R Z5855 u114 114),Z2217,Z2217⟩,⟨(R u60 Z3062 60),(R (R Z6934 u80 80) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z482,Z4604,(R (R (R Z7763 u46 46) u47 47) u94 94),Z482⟩,⟨Z1518,Z5233,Z1518,Z1518⟩,⟨Z2382,(R Z6246 u88 88),Z2382,Z2382⟩,⟨Z3417,(R (R Z7078 u46 46) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z663,(R (R Z4784 u78 78) u91 91),Z663,Z663⟩,⟨(R u4 Z1838 4),(R Z5447 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2658,(R Z6526 u92 92),Z2658,Z2658⟩,⟨Z3620,Z7220,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R Z7415 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),(R Z4926 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2100 57),(R Z5701 u63 63),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2920 57),Z6798,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z321,(R Z4270 u103 103),(R Z7582 u92 92),Z321⟩,⟨(R u121 Z1280 121),Z5076,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,(R Z6014 u46 46),Z2239,Z2239⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6972 u88 88) u94 94),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4686 u114 114),(R (R Z7827 u46 46) u47 47),(R Z540 u91 91)⟩,⟨(R u1 Z1668 1),Z5296,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2443,(R (R Z6310 u80 80) u94 94),Z2443,Z2443⟩,⟨Z3463,(R Z7123 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u95 Z743 95),(R (R Z4806 u78 78) u91 91),(R u95 Z743 95),(R u95 Z743 95)⟩,⟨(R u53 Z1885 53),(R (R Z5482 u91 91) u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u60 (R u56 Z2684 56) 60),Z6634,(R u60 (R u56 Z2684 56) 60),(R u60 (R u56 Z2684 56) 60)⟩,⟨Z3680,(R Z7251 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R (R Z7439 u80 80) u92 92),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z4958 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2158 u46 46),(R (R (R Z5742 u63 63) u103 103) u114 114),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2940 121),(R Z6870 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4367 u63 63) u91 91),(R (R Z7645 u88 88) u94 94),(R u4 Z353 4)⟩,⟨(R Z1338 u92 92),Z5113,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2269,(R Z6090 u47 47),Z2269,Z2269⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7019 u47 47),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4740 u78 78) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1735,Z5338,Z1735,Z1735⟩,⟨Z2482,Z6374,Z2482,Z2482⟩,⟨Z3531,(R Z7155 u47 47),Z3531,Z3531⟩⟩,⟨⟨Z780,(R Z4842 u78 78),Z780,Z780⟩,⟨Z1955,Z5527,Z1955,Z1955⟩,⟨(R u117 Z2737 117),(R Z6679 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3721,(R Z7294 u80 80),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R Z7301 u80 80),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z4849 u78 78) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,(R Z5534 u103 103),Z1963,Z1963⟩,⟨(R u117 Z2744 117),Z6713,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z3992 u78 78) u91 91),(R (R Z7446 u80 80) u94 94),(R u68 Z169 68)⟩,⟨Z1088,(R (R Z4965 u63 63) u91 91),Z1088,Z1088⟩,⟨Z2164,Z5766,Z2164,Z2164⟩,⟨(R u121 Z2945 121),(R Z6890 u92 92),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z387,Z4396,(R (R Z7650 u88 88) u94 94),Z387⟩,⟨Z1349,(R Z5140 u103 103),Z1349,Z1349⟩,⟨Z2279,Z6118,Z2279,Z2279⟩,⟨Z3323,(R Z7028 u47 47),Z3323,Z3323⟩⟩,⟨⟨Z602,(R Z4749 u78 78),Z602,Z602⟩,⟨(R Z1761 u114 114),(R Z5366 u103 103),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2491,(R Z6402 u88 88),Z2491,Z2491⟩,⟨Z3545,(R Z7164 u47 47),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3776,(R Z7357 u94 94),(R u65 Z22 65)⟩,⟨Z911,(R Z4871 u78 78),Z911,Z911⟩,⟨Z2000,(R Z5566 u114 114),Z2000,Z2000⟩,⟨(R u53 Z2762 53),Z6746,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4064 u91 91),(R Z7474 u80 80),(R u65 Z213 65)⟩,⟨Z1130,(R Z5001 u63 63),Z1130,Z1130⟩,⟨Z2187,(R Z5816 u63 63),Z2187,Z2187⟩,⟨Z2999,(R Z6914 u47 47),Z2999,Z2999⟩⟩,⟨⟨Z436,(R (R Z4551 u63 63) u103 103),(R (R Z7730 u47 47) u92 92),Z436⟩,⟨(R Z1473 u31 31),(R Z5207 u63 63),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2336,(R Z6194 u94 94),Z2336,Z2336⟩,⟨Z3376,(R Z7064 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R Z647 u78 78),(R Z4770 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1817 u103 103),(R Z5411 u63 63),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2585,(R Z6474 u88 88),Z2585,Z2585⟩,⟨Z3589,(R (R Z7191 u80 80) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,(R (R Z7392 u46 46) u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4897 u63 63) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2078 u103 103),Z5670,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u56 Z2871 56),(R Z6779 u80 80),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z276 u78 78),Z4182,(R Z7520 u92 92),(R Z276 u78 78)⟩,⟨(R u57 Z1239 57),Z5040,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z5958,Z2223,Z2223⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6942 u46 46) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z493,(R Z4647 u63 63),Z7801,Z493⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z5257 u63 63),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R Z2397 u78 78),Z6270,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3425,Z7089,Z3425,Z3425⟩⟩,⟨⟨(R Z675 u46 46),(R Z4790 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u68 Z1857 68),(R (R Z5457 u91 91) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,(R (R Z6554 u46 46) u94 94),Z2666,Z2666⟩,⟨Z3639,(R (R Z7227 u88 88) u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3862,(R Z7421 u80 80),(R u4 Z145 4)⟩,⟨Z1023,Z4932,Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R Z5715 u103 103),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2928 57),(R Z6823 u88 88),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z333 u103 103),Z4306,(R (R Z7593 u46 46) u94 94),(R Z333 u103 103)⟩,⟨Z1300,(R (R Z5091 u91 91) u103 103),Z1300,Z1300⟩,⟨(R u60 Z2245 60),(R Z6042 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u128 Z3196 128),(R (R Z6988 u46 46) u92 92),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z546,Z4701,(R (R Z7837 u46 46) u47 47),Z546⟩,⟨(R u65 Z1700 65),Z5305,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2451 u103 103),(R Z6330 u80 80),(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3472,(R Z7130 u94 94),Z3472,Z3472⟩⟩,⟨⟨(R u95 Z748 95),(R Z4816 u78 78),(R u95 Z748 95),(R u95 Z748 95)⟩,⟨(R u117 Z1907 117),(R (R Z5493 u63 63) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6654,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3692,(R Z7274 u46 46),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R Z7305 u80 80),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4853 u78 78) u103 103) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1968,(R (R Z5541 u63 63) u103 103),Z1968,Z1968⟩,⟨(R u117 Z2750 117),Z6725,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4016 u78 78),(R (R (R Z7450 u47 47) u80 80) u94 94),(R u68 Z173 68)⟩,⟨Z1099,Z4971,Z1099,Z1099⟩,⟨Z2174,Z5772,Z2174,Z2174⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6896,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4420 u63 63),(R (R Z7674 u46 46) u88 88),(R u1 Z396 1)⟩,⟨(R Z1367 u31 31),Z5150,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2292 u124 124),Z6138,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3337,(R Z7038 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z612,(R (R Z4753 u78 78) u91 91),Z612,Z612⟩,⟨Z1765,Z5375,Z1765,Z1765⟩,⟨(R Z2502 u80 80),Z6422,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3550,(R Z7173 u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,Z7371,(R u65 Z26 65)⟩,⟨(R Z916 u114 114),(R (R Z4877 u78 78) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2030,(R Z5572 u114 114),Z2030,Z2030⟩,⟨(R u117 Z2789 117),(R Z6754 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z225,Z4084,(R (R Z7479 u46 46) u80 80),Z225⟩,⟨(R Z1153 u31 31),(R Z5010 u103 103),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2198,(R Z5831 u63 63),Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R Z6922 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z459,(R Z4585 u63 63),(R (R Z7751 u47 47) u94 94),Z459⟩,⟨Z1505,Z5223,Z1505,Z1505⟩,⟨Z2346,(R Z6218 u46 46),Z2346,Z2346⟩,⟨Z3384,(R (R Z7070 u80 80) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z651,(R Z4775 u78 78),Z651,Z651⟩,⟨(R u4 Z1827 4),(R Z5423 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,(R (R Z6494 u92 92) u94 94),Z2635,Z2635⟩,⟨Z3595,(R Z7197 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R (R Z7401 u80 80) u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),Z4907,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2082 u120 120),(R Z5686 u63 63),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u56 Z2881 56) u64 64),(R (R Z6783 u80 80) u94 94),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨Z289,(R Z4196 u91 91),(R (R Z7528 u47 47) u94 94),Z289⟩,⟨(R u57 Z1251 57),(R (R Z5046 u63 63) u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2230,Z5978,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6961 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z515,Z4656,(R (R Z7812 u46 46) u47 47),Z515⟩,⟨(R u96 (R u95 Z1588 95) 96),(R (R Z5267 u63 63) u103 103),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2428,(R Z6280 u46 46),Z2428,Z2428⟩,⟨Z3446,Z7101,Z3446,Z3446⟩⟩,⟨⟨Z707,(R Z4794 u78 78),Z707,Z707⟩,⟨(R u68 Z1863 68),(R Z5466 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u60 (R u56 Z2671 56) 60),Z6602,(R u60 (R u56 Z2671 56) 60),(R u60 (R u56 Z2671 56) 60)⟩,⟨Z3647,(R (R Z7234 u46 46) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3873,(R (R Z7428 u80 80) u88 88),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),Z4938,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2125 121),(R Z5720 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),(R (R Z6835 u46 46) u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4322 u91 91),(R (R Z7627 u46 46) u47 47),(R u4 Z340 4)⟩,⟨Z1311,(R Z5100 u91 91),Z1311,Z1311⟩,⟨(R u60 Z2254 60),(R Z6062 u94 94),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u128 (R u95 Z3244 95) 128),(R Z6996 u94 94),(R u128 (R u95 Z3244 95) 128),(R u128 (R u95 Z3244 95) 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4729 u63 63),(R Z7844 u46 46),(R u4 Z555 4)⟩,⟨Z1717,(R Z5320 u91 91),Z1717,Z1717⟩,⟨Z2472,(R (R Z6338 u47 47) u80 80),Z2472,Z2472⟩,⟨Z3498,(R (R Z7134 u47 47) u94 94),Z3498,Z3498⟩⟩,⟨⟨(R Z753 u80 80),(R (R Z4820 u78 78) u114 114),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1928,(R (R Z5502 u63 63) u91 91),Z1928,Z1928⟩,⟨(R u53 Z2725 53),(R Z6661 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3708,(R Z7280 u47 47),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z7330,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z4859 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1972,Z5549,Z1972,Z1972⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6734,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4032 u78 78),(R Z7463 u80 80),(R u1 Z180 1)⟩,⟨Z1121,Z4977,Z1121,Z1121⟩,⟨Z2178,(R (R Z5778 u63 63) u114 114),Z2178,Z2178⟩,⟨(R u57 Z2953 57),(R Z6902 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4511 u63 63),(R (R Z7683 u46 46) u88 88),(R u65 Z418 65)⟩,⟨(R u60 Z1404 60),Z5176,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6157 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3352,(R Z7049 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z637,(R Z4759 u78 78),Z637,Z637⟩,⟨Z1788,Z5390,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6442,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3568,(R Z7178 u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R Z7380 u47 47),(R u65 Z30 65)⟩,⟨Z935,(R (R Z4883 u78 78) u114 114),Z935,Z935⟩,⟨(R u56 Z2038 56),(R Z5580 u63 63),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z6764 u80 80),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z248,Z4104,(R (R Z7484 u46 46) u80 80),Z248⟩,⟨Z1174,(R Z5020 u63 63),Z1174,Z1174⟩,⟨Z2213,(R (R Z5842 u63 63) u114 114),Z2213,Z2213⟩,⟨(R u121 Z3037 121),(R Z6929 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z466,Z4596,(R Z7757 u94 94),Z466⟩,⟨Z1509,Z5227,Z1509,Z1509⟩,⟨Z2377,(R Z6234 u80 80),Z2377,Z2377⟩,⟨Z3412,(R Z7075 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z657,(R Z4779 u78 78),Z657,Z657⟩,⟨(R u4 Z1834 4),(R (R Z5443 u91 91) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2648,(R Z6514 u92 92),Z2648,Z2648⟩,⟨Z3602,(R Z7211 u46 46),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3835,(R (R Z7411 u80 80) u88 88),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R Z4920 u63 63),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u57 Z2091 57),(R Z5693 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2916 57),(R (R Z6789 u46 46) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z302,Z4246,(R (R Z7567 u88 88) u92 92),Z302⟩,⟨(R u121 Z1270 121),Z5064,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,Z5998,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6968 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z523,(R Z4673 u114 114),(R Z7823 u46 46),Z523⟩,⟨(R u95 Z1599 95),(R Z5276 u63 63),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨Z2434,(R Z6298 u80 80),Z2434,Z2434⟩,⟨Z3458,(R (R Z7115 u47 47) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R (R Z4801 u78 78) u91 91),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨(R u53 Z1874 53),(R (R Z5475 u91 91) u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u60 Z2680 60),(R Z6618 u47 47),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3674,(R (R Z7244 u46 46) u92 92),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,(R (R Z7432 u80 80) u88 88),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),(R Z4954 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2138,(R Z5736 u103 103),Z2138,Z2138⟩,⟨(R u121 Z2937 121),(R (R Z6844 u46 46) u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4362 u91 91),(R (R (R Z7639 u46 46) u88 88) u92 92),(R u4 Z347 4)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5108,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R u60 Z2259 60),Z6082,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u95 Z3256 95),(R Z7013 u47 47),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4734 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1726,Z5331,Z1726,Z1726⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6358 u92 92),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3527,Z7147,Z3527,Z3527⟩⟩,⟨⟨Z767,(R (R Z4838 u78 78) u103 103),Z767,Z767⟩,⟨(R Z1949 u46 46),Z5523,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2732 53),(R Z6674 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3716,(R (R Z7287 u46 46) u47 47),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3761,(R (R Z7343 u92 92) u94 94),(R u1 Z17 1)⟩,⟨Z885,(R (R Z4867 u63 63) u78 78),Z885,Z885⟩,⟨Z1976,Z5559,Z1976,Z1976⟩,⟨(R u53 Z2758 53),Z6740,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4048 u63 63) u78 78),(R Z7468 u80 80),(R u65 Z206 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4993,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2183,(R Z5795 u63 63),Z2183,Z2183⟩,⟨(R u121 Z2978 121),(R Z6907 u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4530 u103 103) u114 114),(R (R (R Z7694 u47 47) u92 92) u94 94),(R u65 Z427 65)⟩,⟨(R Z1469 u31 31),(R Z5186 u63 63),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2325,(R Z6174 u80 80),Z2325,Z2325⟩,⟨Z3359,(R Z7056 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z641,(R Z4766 u78 78),Z641,Z641⟩,⟨(R Z1813 u103 103),(R Z5403 u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6462 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3579,(R Z7185 u47 47),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R Z7385 u47 47),(R u65 Z34 65)⟩,⟨Z942,(R (R Z4889 u78 78) u114 114),Z942,Z942⟩,⟨(R u56 Z2050 56),(R (R Z5657 u103 103) u114 114),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u117 Z2843 117),Z6773,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z257,(R Z4119 u63 63),(R Z7507 u88 88),Z257⟩,⟨(R u56 Z1189 56),Z5029,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2219,(R (R Z5856 u63 63) u114 114),Z2219,Z2219⟩,⟨(R u60 Z3068 60),(R (R Z6935 u80 80) u92 92),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z487 u78 78),Z4616,(R (R Z7764 u46 46) u94 94),(R Z487 u78 78)⟩,⟨Z1519,(R Z5234 u63 63),Z1519,Z1519⟩,⟨Z2385,(R Z6250 u92 92),Z2385,Z2385⟩,⟨Z3418,(R (R Z7079 u47 47) u80 80),Z3418,Z3418⟩⟩,⟨⟨Z664,(R Z4785 u78 78),Z664,Z664⟩,⟨(R u68 Z1848 68),(R (R Z5448 u91 91) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,(R Z6538 u94 94),Z2660,Z2660⟩,⟨Z3632,Z7221,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3858,(R Z7417 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),Z4928,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2102 57),(R Z5707 u63 63),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2921 57),Z6800,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z328,Z4278,(R (R Z7584 u46 46) u92 92),Z328⟩,⟨(R Z1282 u91 91),Z5081,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2240,(R Z6018 u47 47),Z2240,Z2240⟩,⟨(R Z3180 u64 64),(R Z6976 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z541,(R (R Z4689 u63 63) u114 114),(R Z7830 u47 47),Z541⟩,⟨(R u65 Z1689 65),(R Z5297 u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2446,(R Z6318 u80 80),Z2446,Z2446⟩,⟨Z3467,(R (R Z7124 u46 46) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z744,(R (R Z4811 u78 78) u91 91),Z744,Z744⟩,⟨(R u53 Z1887 53),(R Z5486 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z6638 u46 46),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,⟨Z3682,(R Z7252 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3898,(R (R (R Z7440 u46 46) u80 80) u92 92),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z4959 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2159 u46 46),(R (R Z5752 u63 63) u103 103),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2941 121),Z6872,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4368 u63 63) u91 91),(R (R Z7646 u88 88) u94 94),(R u68 Z361 68)⟩,⟨(R Z1339 u94 94),(R Z5114 u63 63),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2270,Z6094,Z2270,Z2270⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7022,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4742 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1736,(R Z5339 u63 63),Z1736,Z1736⟩,⟨(R u128 Z2483 128),Z6378,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3534,(R Z7159 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R Z781 u32 32),(R (R Z4843 u78 78) u114 114),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1957,Z5530,Z1957,Z1957⟩,⟨(R u117 Z2738 117),Z6682,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3722,(R (R Z7295 u80 80) u88 88),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,(R Z7302 u80 80),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z4850 u78 78) u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1964,(R Z5535 u103 103),Z1964,Z1964⟩,⟨(R u117 Z2745 117),(R Z6716 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z3995 u78 78),(R (R Z7447 u80 80) u94 94),(R u68 Z170 68)⟩,⟨Z1090,Z4967,Z1090,Z1090⟩,⟨Z2166,(R Z5767 u63 63),Z2166,Z2166⟩,⟨Z2946,(R Z6891 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z389 1),(R Z4417 u63 63),(R Z7660 u88 88),(R u1 Z389 1)⟩,⟨Z1355,(R Z5141 u103 103),Z1355,Z1355⟩,⟨(R Z2289 u124 124),(R Z6122 u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3325,(R (R Z7031 u46 46) u47 47),Z3325,Z3325⟩⟩,⟨⟨Z603,(R (R Z4750 u63 63) u78 78),Z603,Z603⟩,⟨(R Z1762 u114 114),(R Z5371 u103 103),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u128 Z2492 128),(R Z6406 u92 92),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3546,(R (R Z7167 u46 46) u47 47),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3778,(R (R Z7358 u46 46) u94 94),(R u65 Z23 65)⟩,⟨(R Z913 u114 114),(R Z4874 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z2001 u47 47),Z5567,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2763 53),Z6748,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4068,(R (R Z7475 u46 46) u80 80),(R u65 Z214 65)⟩,⟨Z1132,(R Z5003 u103 103),Z1132,Z1132⟩,⟨Z2188,(R Z5822 u63 63),Z2188,Z2188⟩,⟨(R u60 (R u57 Z3001 57) 60),Z6919,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z440,(R (R Z4552 u63 63) u103 103),(R Z7742 u94 94),Z440⟩,⟨(R u95 Z1485 95),(R Z5215 u91 91),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2342,Z6202,Z2342,Z2342⟩,⟨Z3378,(R Z7065 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R Z648 u78 78),(R Z4772 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1818,(R Z5417 u63 63),Z1818,Z1818⟩,⟨Z2613,(R (R Z6478 u46 46) u88 88),Z2613,Z2613⟩,⟨Z3591,(R (R Z7192 u80 80) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,(R Z7395 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z969 u91 91),(R (R Z4903 u63 63) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5671 u63 63),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u56 Z2875 56),(R Z6780 u80 80),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4186 u63 63),(R Z7525 u94 94),(R Z279 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5041 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z5966,Z2224,Z2224⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6943 u47 47) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z505,(R Z4648 u63 63),(R Z7805 u47 47),Z505⟩,⟨(R u96 (R u95 Z1582 95) 96),(R Z5258 u103 103),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨(R Z2398 u78 78),Z6274,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3427,(R Z7091 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R Z677 u46 46),(R Z4791 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u68 Z1859 68),(R (R (R Z5458 u91 91) u103 103) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u56 Z2667 56),(R (R Z6556 u46 46) u94 94),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3641,(R (R Z7228 u88 88) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3863,(R (R (R Z7423 u80 80) u88 88) u92 92),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),Z4935,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2119 121),(R (R Z5716 u63 63) u103 103),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2929 57),(R Z6824 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,(R Z4309 u63 63),(R (R Z7594 u47 47) u94 94),Z334⟩,⟨Z1302,(R Z5092 u91 91),Z1302,Z1302⟩,⟨(R u60 Z2248 60),Z6046,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u128 Z3198 128),(R (R Z6989 u47 47) u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4705 u63 63),(R Z7838 u46 46),(R u4 Z548 4)⟩,⟨(R u65 Z1703 65),(R Z5306 u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u103 103),(R (R Z6333 u46 46) u80 80),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3488,(R Z7131 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z749,(R Z4817 u78 78),Z749,Z749⟩,⟨(R u117 Z1914 117),(R (R Z5494 u91 91) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z6657 u46 46),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,⟨Z3696,(R Z7275 u47 47),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3738,(R Z7321 u92 92),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R (R Z4854 u78 78) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1969,Z5544,Z1969,Z1969⟩,⟨(R u117 Z2751 117),(R Z6727 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4023 u78 78),(R (R Z7451 u80 80) u94 94),(R u68 Z174 68)⟩,⟨Z1100,Z4972,Z1100,Z1100⟩,⟨Z2175,(R Z5773 u63 63),Z2175,Z2175⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z6897 u46 46),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u1 Z398 1),Z4486,(R (R Z7675 u47 47) u88 88),(R u1 Z398 1)⟩,⟨Z1397,(R Z5156 u63 63),Z1397,Z1397⟩,⟨(R Z2293 u124 124),Z6146,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3339,(R Z7042 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z614,(R Z4754 u78 78),Z614,Z614⟩,⟨Z1770,(R Z5381 u63 63),Z1770,Z1770⟩,⟨Z2507,Z6425,Z2507,Z2507⟩,⟨Z3563,Z7175,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,Z7372,(R u65 Z27 65)⟩,⟨Z917,(R Z4878 u78 78),Z917,Z917⟩,⟨Z2032,(R Z5575 u114 114),Z2032,Z2032⟩,⟨Z2806,Z6758,Z2806,Z2806⟩⟩,⟨⟨Z228,Z4088,(R (R Z7480 u47 47) u80 80),Z228⟩,⟨(R Z1155 u31 31),(R (R Z5011 u63 63) u103 103),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2204,(R Z5837 u63 63),Z2204,Z2204⟩,⟨(R u57 Z3014 57),Z6925,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z461,(R Z4586 u63 63),(R Z7754 u94 94),Z461⟩,⟨Z1506,(R Z5224 u103 103),Z1506,Z1506⟩,⟨Z2347,(R Z6220 u46 46),Z2347,Z2347⟩,⟨Z3385,(R (R Z7071 u80 80) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z653,(R Z4776 u78 78),Z653,Z653⟩,⟨(R u4 Z1828 4),(R Z5424 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,(R Z6502 u92 92),Z2639,Z2639⟩,⟨Z3596,(R (R Z7198 u46 46) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3831,(R Z7405 u80 80),Z88⟩,⟨(R u4 Z978 4),Z4912,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2083,(R Z5687 u114 114),Z2083,Z2083⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z6786 u80 80),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z290,(R Z4210 u103 103),(R Z7529 u94 94),Z290⟩,⟨(R u57 Z1253 57),(R Z5050 u63 63),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2232,(R Z5982 u88 88),Z2232,Z2232⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6964,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z517,Z4666,(R Z7819 u46 46),Z517⟩,⟨(R u96 (R u95 Z1589 95) 96),Z5270,(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,⟨Z2430,(R Z6284 u47 47),Z2430,Z2430⟩,⟨Z3451,(R Z7103 u46 46),Z3451,Z3451⟩⟩,⟨⟨Z710,(R Z4797 u78 78),Z710,Z710⟩,⟨(R u68 Z1864 68),(R (R Z5467 u91 91) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u56 Z2673 56),Z6606,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3651,(R (R Z7235 u47 47) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3874,(R (R Z7429 u80 80) u88 88),(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),Z4950,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2126 121),(R Z5723 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),(R Z6840 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4326 u91 91) u103 103),(R Z7628 u46 46),(R u4 Z341 4)⟩,⟨Z1313,(R (R Z5101 u63 63) u91 91),Z1313,Z1313⟩,⟨Z2255,Z6070,Z2255,Z2255⟩,⟨(R u128 Z3245 128),(R (R Z6997 u46 46) u94 94),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4730 u63 63),(R (R Z7849 u46 46) u47 47),(R u4 Z557 4)⟩,⟨Z1718,(R Z5325 u91 91),Z1718,Z1718⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6342 u80 80),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3501,(R Z7135 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z759,(R Z4821 u78 78),Z759,Z759⟩,⟨Z1937,(R (R Z5508 u63 63) u91 91),Z1937,Z1937⟩,⟨(R u53 Z2728 53),(R Z6662 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3710,(R Z7283 u46 46),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R (R Z7333 u88 88) u94 94),(R u1 Z14 1)⟩,⟨Z864,(R Z4861 u78 78),Z864,Z864⟩,⟨Z1973,(R Z5550 u63 63),Z1973,Z1973⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z6736 u88 88),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4044 u78 78),(R (R Z7464 u46 46) u80 80),(R u1 Z186 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4978 u63 63),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2180,(R Z5782 u63 63),Z2180,Z2180⟩,⟨(R u57 Z2954 57),Z6904,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4520 u103 103),(R (R Z7691 u92 92) u94 94),(R u65 Z421 65)⟩,⟨(R Z1415 u32 32),(R Z5177 u63 63),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6158 u47 47),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3353,(R Z7050 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z638,(R Z4760 u78 78),Z638,Z638⟩,⟨Z1789,(R Z5396 u63 63),Z1789,Z1789⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6450 u88 88) u92 92),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3570,Z7181,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,Z7381,(R u65 Z31 65)⟩,⟨Z938,(R Z4884 u78 78),Z938,Z938⟩,⟨(R u56 Z2040 56),(R Z5586 u63 63),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u53 Z2818 53),(R Z6767 u88 88),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z249,Z4116,(R (R Z7486 u47 47) u80 80),Z249⟩,⟨(R u95 Z1175 95),Z5021,(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R Z2215 u47 47),(R Z5846 u63 63),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3039 121),Z6930,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z469,(R Z4599 u114 114),(R (R Z7759 u46 46) u94 94),Z469⟩,⟨Z1510,Z5228,Z1510,Z1510⟩,⟨Z2379,Z6238,Z2379,Z2379⟩,⟨Z3413,(R Z7076 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z658,(R Z4782 u78 78),Z658,Z658⟩,⟨(R u4 Z1836 4),(R Z5444 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,(R (R Z6518 u46 46) u92 92),Z2649,Z2649⟩,⟨Z3603,(R Z7215 u88 88),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,(R (R Z7412 u80 80) u92 92),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),Z4921,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2093 57),(R Z5696 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2917 57),(R (R Z6790 u47 47) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z303,(R Z4250 u63 63),(R (R Z7568 u88 88) u94 94),Z303⟩,⟨(R u121 Z1271 121),(R Z5072 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,Z6002,Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6969,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z526,(R Z4674 u114 114),(R Z7824 u47 47),Z526⟩,⟨(R u95 (R Z1605 u91 91) 95),Z5283,(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨Z2439,(R (R Z6302 u80 80) u88 88),Z2439,Z2439⟩,⟨Z3460,(R (R Z7118 u92 92) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),(R (R (R Z4802 u78 78) u91 91) u103 103),(R (R Z730 u31 31) u47 47),(R (R Z730 u31 31) u47 47)⟩,⟨(R u53 Z1879 53),(R Z5476 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u60 Z2681 60),Z6622,(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3675,(R (R Z7245 u47 47) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,(R (R (R Z7434 u80 80) u92 92) u94 94),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),(R (R Z4955 u91 91) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2151,(R (R Z5737 u63 63) u103 103),Z2151,Z2151⟩,⟨(R u121 Z2938 121),(R (R Z6845 u47 47) u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4363 u91 91),(R (R Z7641 u88 88) u92 92),(R u4 Z351 4)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5109 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u60 Z2261 60),(R Z6086 u46 46),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7017,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4737 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1729,Z5332,Z1729,Z1729⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6362 u94 94),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3528,Z7152,Z3528,Z3528⟩⟩,⟨⟨Z773,(R Z4839 u78 78),Z773,Z773⟩,⟨Z1951,Z5524,Z1951,Z1951⟩,⟨(R u53 Z2735 53),(R Z6677 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3718,(R Z7288 u46 46),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7347 u92 92),(R u1 Z18 1)⟩,⟨Z888,(R Z4868 u78 78),Z888,Z888⟩,⟨Z1981,Z5561,Z1981,Z1981⟩,⟨(R u53 Z2759 53),Z6742,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4052,(R (R Z7470 u46 46) u80 80),(R u65 Z207 65)⟩,⟨(R Z1127 u94 94),Z4995,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2184,(R Z5801 u63 63),Z2184,Z2184⟩,⟨(R u121 Z2979 121),Z6910,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4536 u103 103),(R (R Z7695 u92 92) u94 94),(R u65 Z428 65)⟩,⟨(R Z1470 u31 31),(R Z5192 u63 63),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2328,Z6182,Z2328,Z2328⟩,⟨Z3372,(R Z7057 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z644,(R (R Z4767 u63 63) u78 78),Z644,Z644⟩,⟨(R Z1814 u103 103),(R Z5406 u114 114),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2576,(R Z6469 u88 88),Z2576,Z2576⟩,⟨Z3583,(R Z7188 u80 80),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,Z7386,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z964 u91 91),(R (R Z4892 u78 78) u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2052,(R Z5661 u103 103),Z2052,Z2052⟩,⟨(R u117 Z2845 117),Z6774,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z264,(R Z4120 u63 63),(R Z7510 u88 88),Z264⟩,⟨(R u56 Z1192 56),Z5034,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2220,(R (R Z5862 u63 63) u114 114),Z2220,Z2220⟩,⟨(R u60 Z3072 60),(R (R Z6936 u80 80) u94 94),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4619 u63 63),(R (R Z7766 u47 47) u94 94),(R Z488 u78 78)⟩,⟨Z1520,(R Z5247 u103 103),Z1520,Z1520⟩,⟨Z2388,(R Z6254 u94 94),Z2388,Z2388⟩,⟨Z3420,(R Z7080 u80 80),Z3420,Z3420⟩⟩,⟨⟨Z666,(R Z4787 u78 78),Z666,Z666⟩,⟨(R u68 Z1851 68),(R Z5452 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,(R Z6542 u94 94),Z2661,Z2661⟩,⟨Z3633,Z7222,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3859,(R Z7418 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),Z4929,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2105,(R Z5708 u103 103),Z2105,Z2105⟩,⟨(R u57 Z2922 57),Z6801,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z329 u103 103),Z4282,(R Z7586 u92 92),(R Z329 u103 103)⟩,⟨Z1288,Z5086,Z1288,Z1288⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6978 u46 46) u88 88),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4690 u63 63) u114 114),(R Z7833 u46 46),(R Z543 u91 91)⟩,⟨(R u65 Z1692 65),(R Z5298 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2448 u103 103),(R Z6322 u80 80),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3469,(R (R Z7125 u47 47) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u95 Z745 95),(R (R (R Z4812 u63 63) u78 78) u91 91),(R u95 Z745 95),(R u95 Z745 95)⟩,⟨(R u53 Z1888 53),(R (R Z5487 u63 63) u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z6642 u47 47),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,⟨Z3684,(R (R Z7253 u46 46) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3914 u91 91),(R (R (R Z7441 u47 47) u80 80) u92 92),(R u68 Z166 68)⟩,⟨Z1076,(R (R Z4960 u91 91) u114 114),Z1076,Z1076⟩,⟨(R Z2161 u46 46),(R Z5760 u63 63),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2942 121),(R (R Z6878 u46 46) u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4393,(R (R Z7647 u88 88) u94 94),(R u68 Z367 68)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5136,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2272,Z6106,Z2272,Z2272⟩,⟨Z3317,(R Z7023 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z587 68),(R Z4744 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1743,(R Z5352 u103 103),Z1743,Z1743⟩,⟨Z2485,Z6382,Z2485,Z2485⟩,⟨Z3536,(R Z7160 u47 47),Z3536,Z3536⟩⟩,⟨⟨(R Z783 u32 32),(R Z4844 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1959,(R Z5531 u63 63),Z1959,Z1959⟩,⟨(R u117 Z2740 117),(R (R Z6690 u46 46) u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3725,(R (R Z7296 u80 80) u92 92),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R (R Z7303 u46 46) u80 80),(R u1 Z7 1)⟩,⟨(R u1 Z819 1),(R (R Z4851 u78 78) u103 103),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1965,(R Z5537 u103 103),Z1965,Z1965⟩,⟨(R u117 Z2747 117),(R Z6719 u88 88),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3996 u78 78),(R (R Z7448 u80 80) u94 94),(R u68 Z171 68)⟩,⟨Z1093,(R Z4968 u103 103),Z1093,Z1093⟩,⟨Z2171,(R Z5768 u114 114),Z2171,Z2171⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6893,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4418 u63 63),(R Z7665 u88 88),(R u1 Z392 1)⟩,⟨(R Z1363 u31 31),(R Z5146 u103 103),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2290,(R Z6126 u92 92),Z2290,Z2290⟩,⟨Z3331,(R Z7032 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z607,(R Z4751 u78 78),Z607,Z607⟩,⟨(R Z1763 u114 114),(R (R Z5372 u63 63) u103 103),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u128 Z2494 128),(R Z6410 u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3547,(R Z7168 u46 46),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3780,(R (R Z7359 u47 47) u94 94),(R u65 Z24 65)⟩,⟨(R Z914 u114 114),(R (R Z4875 u63 63) u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z2002 u47 47),Z5570,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2787 117),(R Z6749 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4076,(R (R Z7476 u47 47) u80 80),(R u65 Z218 65)⟩,⟨Z1135,(R Z5004 u103 103),Z1135,Z1135⟩,⟨Z2189,(R Z5823 u114 114),Z2189,Z2189⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z6920 u88 88),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z447,Z4562,(R Z7743 u94 94),Z447⟩,⟨(R u95 Z1487 95),(R (R Z5216 u91 91) u114 114),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2344,Z6206,Z2344,Z2344⟩,⟨Z3380,Z7066,Z3380,Z3380⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4773 u78 78) u103 103),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u4 Z1822 4),(R (R Z5420 u91 91) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,(R Z6486 u88 88),Z2623,Z2623⟩,⟨Z3593,(R Z7195 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3828,(R (R Z7399 u80 80) u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,Z4905,Z970,Z970⟩,⟨(R (R Z2080 u103 103) u120 120),Z5678,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 Z2878 56),(R (R Z6781 u80 80) u88 88),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4188 u63 63),(R Z7526 u94 94),(R Z280 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5042 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R Z5970 u80 80),Z2225,Z2225⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6944 u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z512,(R Z4650 u114 114),Z7806,Z512⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5261 u103 103),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R Z2399 u78 78),(R Z6277 u46 46),(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3428,Z7093,Z3428,Z3428⟩⟩,⟨⟨Z705,(R Z4792 u78 78),Z705,Z705⟩,⟨(R u68 Z1860 68),(R (R Z5462 u91 91) u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u60 Z2668 60),(R (R Z6558 u47 47) u94 94),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3642,(R Z7232 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3866,(R (R (R Z7424 u80 80) u88 88) u94 94),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R Z4936 u63 63),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2121 121),(R Z5718 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2930 121),(R (R Z6825 u46 46) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4310 u63 63),(R Z7620 u47 47),(R u4 Z335 4)⟩,⟨Z1305,(R Z5095 u91 91),Z1305,Z1305⟩,⟨(R u60 Z2250 60),Z6050,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3209 u94 94),(R Z6990 u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4706 u63 63),(R Z7840 u47 47),(R u4 Z551 4)⟩,⟨Z1706,(R Z5312 u63 63),Z1706,Z1706⟩,⟨(R Z2453 u103 103),(R (R Z6334 u46 46) u80 80),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3489,(R Z7132 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u95 Z750 95),(R Z4818 u78 78),(R u95 Z750 95),(R u95 Z750 95)⟩,⟨(R u117 Z1917 117),(R (R Z5497 u91 91) u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),(R Z6658 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3703,Z7278,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R Z7322 u94 94),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R (R Z4857 u78 78) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1970,(R Z5545 u114 114),Z1970,Z1970⟩,⟨(R u117 Z2752 117),Z6732,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z175,(R (R Z4028 u78 78) u114 114),(R Z7461 u80 80),Z175⟩,⟨Z1101,(R Z4973 u114 114),Z1101,Z1101⟩,⟨Z2176,(R Z5774 u114 114),Z2176,Z2176⟩,⟨(R u57 Z2951 57),(R Z6898 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4509 u63 63),(R Z7676 u88 88),(R u1 Z405 1)⟩,⟨(R u60 Z1398 60),Z5163,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R Z2294 u124 124),Z6150,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3341,(R Z7043 u94 94),Z3341,Z3341⟩⟩,⟨⟨Z615,(R (R Z4757 u78 78) u103 103),Z615,Z615⟩,⟨Z1782,Z5388,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6430,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3564,(R Z7176 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,Z7377,(R u65 Z28 65)⟩,⟨Z926,(R Z4881 u78 78),Z926,Z926⟩,⟨(R u56 Z2033 56),(R (R Z5576 u63 63) u114 114),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6760 u46 46),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z237,Z4092,(R Z7481 u80 80),Z237⟩,⟨(R u95 Z1169 95),Z5014,(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R Z2210 u47 47),(R Z5838 u114 114),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3015 57),Z6926,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z462,(R Z4587 u63 63),(R (R Z7755 u46 46) u94 94),Z462⟩,⟨Z1507,Z5225,Z1507,Z1507⟩,⟨Z2375,(R Z6222 u47 47),Z2375,Z2375⟩,⟨Z3386,(R (R Z7072 u80 80) u94 94),Z3386,Z3386⟩⟩,⟨⟨Z654,(R Z4777 u78 78),Z654,Z654⟩,⟨(R u4 Z1831 4),(R Z5429 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2644,(R Z6506 u92 92),Z2644,Z2644⟩,⟨Z3599,(R (R Z7199 u47 47) u80 80),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3832,(R Z7406 u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R Z4915 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2086 57),Z5691,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u56 Z2885 56) u64 64),(R Z6787 u80 80),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨Z296,Z4226,Z7540,Z296⟩,⟨(R u57 Z1254 57),(R Z5056 u63 63),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2233,(R Z5986 u92 92),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6965,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z518,(R Z4670 u63 63),(R Z7820 u47 47),Z518⟩,⟨(R u95 Z1594 95),(R Z5271 u114 114),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2431,Z6286,Z2431,Z2431⟩,⟨Z3452,(R (R Z7108 u88 88) u94 94),Z3452,Z3452⟩⟩,⟨⟨Z716,(R (R Z4798 u63 63) u78 78),Z716,Z716⟩,⟨Z1865,(R Z5471 u91 91),Z1865,Z1865⟩,⟨(R u60 Z2675 60),Z6610,(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3671,(R Z7242 u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,(R (R (R Z7430 u46 46) u80 80) u88 88),(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),(R Z4951 u63 63),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2128 121),(R (R Z5724 u63 63) u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2935 121),(R Z6842 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4328 u91 91) u103 103),(R (R (R Z7633 u88 88) u92 92) u94 94),(R u4 Z345 4)⟩,⟨Z1322,(R Z5104 u103 103),Z1322,Z1322⟩,⟨(R u60 Z2256 60),Z6074,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u128 (R u95 Z3246 95) 128),(R (R Z6998 u47 47) u94 94),(R u128 (R u95 Z3246 95) 128),(R u128 (R u95 Z3246 95) 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4731 u63 63),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1720,(R (R Z5326 u63 63) u91 91),Z1720,Z1720⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6350,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3503,Z7145,Z3503,Z3503⟩⟩,⟨⟨Z762,(R Z4824 u78 78),Z762,Z762⟩,⟨(R Z1945 u46 46),(R Z5521 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2729 53),Z6666,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3712,(R Z7284 u47 47),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R Z7337 u88 88),(R u1 Z15 1)⟩,⟨Z877,(R (R Z4862 u78 78) u114 114),Z877,Z877⟩,⟨Z1974,Z5552,Z1974,Z1974⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z6737 u92 92),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4045 u63 63) u78 78),(R (R Z7465 u47 47) u80 80),(R u1 Z192 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z4991 u103 103),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2181,(R Z5788 u63 63),Z2181,Z2181⟩,⟨(R u57 Z2955 57),(R Z6905 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4526 u103 103),(R (R Z7692 u92 92) u94 94),(R u65 Z422 65)⟩,⟨Z1447,(R Z5181 u114 114),Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u47 47),Z6162,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3355,(R Z7053 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z639,(R Z4761 u78 78),Z639,Z639⟩,⟨Z1799,Z5401,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6454 u88 88) u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,Z7182,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7383,(R u65 Z32 65)⟩,⟨Z940,(R Z4887 u78 78),Z940,Z940⟩,⟨(R u56 Z2044 56),(R Z5653 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u53 Z2819 53),(R Z6768 u92 92),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z250,(R Z4117 u63 63),(R (R Z7501 u88 88) u92 92),Z250⟩,⟨(R Z1178 u88 88),Z5027,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2216,(R Z5852 u63 63),Z2216,Z2216⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6933 u80 80),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z476,(R Z4600 u114 114),(R (R Z7760 u47 47) u94 94),Z476⟩,⟨Z1517,Z5230,Z1517,Z1517⟩,⟨Z2380,Z6242,Z2380,Z2380⟩,⟨Z3415,(R Z7077 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z660,(R (R Z4783 u63 63) u78 78),Z660,Z660⟩,⟨(R u4 Z1837 4),(R Z5445 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2656,(R (R Z6522 u47 47) u92 92),Z2656,Z2656⟩,⟨Z3613,(R Z7216 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,(R (R Z7413 u80 80) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),(R Z4922 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2095 57),(R (R Z5697 u63 63) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),(R Z6791 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z306,(R Z4252 u63 63),(R Z7576 u88 88),Z306⟩,⟨(R u121 Z1279 121),Z5074,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,Z6010,Z2238,Z2238⟩,⟨Z3158,(R (R Z6971 u88 88) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z532,(R Z4676 u114 114),Z7825,Z532⟩,⟨(R u1 Z1663 1),(R Z5291 u63 63),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,(R (R Z6306 u80 80) u92 92),Z2440,Z2440⟩,⟨Z3462,(R Z7122 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R (R Z731 u31 31) u47 47),(R (R Z4805 u78 78) u91 91),(R (R Z731 u31 31) u47 47),(R (R Z731 u31 31) u47 47)⟩,⟨(R u53 Z1883 53),(R (R Z5480 u63 63) u91 91),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u60 (R u56 Z2683 56) 60),Z6630,(R u60 (R u56 Z2683 56) 60),(R u60 (R u56 Z2683 56) 60)⟩,⟨Z3677,(R Z7246 u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,(R (R Z7438 u80 80) u92 92),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),(R Z4957 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2157 u46 46),(R (R Z5741 u103 103) u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2939 121),(R Z6846 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4366 u63 63) u91 91),(R (R Z7644 u88 88) u94 94),(R u4 Z352 4)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5110,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2264,(R Z6089 u47 47),Z2264,Z2264⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7018 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4739 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1734,Z5333,Z1734,Z1734⟩,⟨Z2481,Z6370,Z2481,Z2481⟩,⟨Z3530,(R Z7154 u46 46),Z3530,Z3530⟩⟩,⟨⟨(R Z779 u32 32),(R Z4840 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1954,Z5525,Z1954,Z1954⟩,⟨(R u53 Z2736 53),(R Z6678 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3719,(R Z7290 u47 47),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R (R Z7349 u46 46) u92 92),(R u65 Z20 65)⟩,⟨Z895,(R Z4869 u78 78),Z895,Z895⟩,⟨Z1984,Z5564,Z1984,Z1984⟩,⟨(R u53 Z2760 53),(R Z6744 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4056,(R (R Z7471 u47 47) u80 80),(R u65 Z208 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z4996 u114 114),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2185,(R Z5805 u114 114),Z2185,Z2185⟩,⟨(R u121 Z2982 121),Z6911,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4546 u103 103),(R (R Z7720 u47 47) u92 92),(R u65 Z430 65)⟩,⟨(R Z1471 u31 31),Z5201,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2330,(R Z6185 u88 88),Z2330,Z2330⟩,⟨Z3373,(R Z7058 u94 94),Z3373,Z3373⟩⟩,⟨⟨Z645,(R Z4768 u78 78),Z645,Z645⟩,⟨Z1815,(R (R Z5407 u63 63) u114 114),Z1815,Z1815⟩,⟨Z2581,(R Z6470 u88 88),Z2581,Z2581⟩,⟨Z3585,(R Z7189 u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3809,(R Z7388 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,(R (R (R Z4893 u63 63) u78 78) u114 114),Z966,Z966⟩,⟨Z2067,(R (R Z5662 u63 63) u103 103),Z2067,Z2067⟩,⟨(R u117 Z2847 117),(R Z6775 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z270,Z4127,(R Z7516 u92 92),Z270⟩,⟨(R Z1203 u32 32),(R Z5035 u63 63),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2221,(R Z5868 u63 63),Z2221,Z2221⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6939 u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4620 u63 63),Z7797,(R Z491 u78 78)⟩,⟨(R Z1521 u32 32),Z5248,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2391,Z6262,Z2391,Z2391⟩,⟨Z3422,(R Z7085 u94 94),Z3422,Z3422⟩⟩,⟨⟨Z669,(R (R Z4788 u78 78) u103 103),Z669,Z669⟩,⟨(R u68 Z1853 68),(R (R Z5453 u63 63) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2662,(R Z6546 u94 94),Z2662,Z2662⟩,⟨Z3635,(R Z7223 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3860,(R (R Z7419 u46 46) u80 80),(R u4 Z143 4)⟩,⟨(R u68 Z1006 68),Z4930,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2112 121),(R Z5709 u103 103),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2926 57),(R Z6806 u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z330 u103 103),Z4286,(R Z7591 u94 94),(R Z330 u103 103)⟩,⟨Z1290,(R Z5087 u63 63),Z1290,Z1290⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6979 u47 47) u88 88),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4691 u63 63) u114 114),(R Z7834 u47 47),(R Z544 u91 91)⟩,⟨(R u65 Z1694 65),(R Z5301 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u103 103),(R Z6326 u80 80),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3470,(R Z7126 u92 92),Z3470,Z3470⟩⟩,⟨⟨Z746,(R Z4814 u78 78),Z746,Z746⟩,⟨(R u117 Z1903 117),(R (R Z5488 u91 91) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6646,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3689,(R (R Z7254 u47 47) u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3984 u78 78),(R (R Z7442 u80 80) u92 92),(R u68 Z167 68)⟩,⟨Z1077,(R Z4961 u91 91),Z1077,Z1077⟩,⟨(R Z2162 u46 46),Z5761,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2943 121),(R Z6879 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4394,(R (R (R Z7648 u46 46) u88 88) u94 94),(R u68 Z373 68)⟩,⟨Z1343,(R Z5137 u63 63),Z1343,Z1343⟩,⟨Z2273,(R Z6110 u80 80),Z2273,Z2273⟩,⟨Z3319,(R Z7024 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z4745 u78 78) u114 114),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1749,Z5356,Z1749,Z1749⟩,⟨(R u128 Z2486 128),(R Z6386 u46 46),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3540,Z7161,Z3540,Z3540⟩⟩,⟨⟨(R Z784 u32 32),(R Z4847 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1961,(R Z5532 u103 103),Z1961,Z1961⟩,⟨(R u117 Z2741 117),(R Z6694 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3726,(R (R Z7297 u80 80) u94 94),Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32703 ok32703)
