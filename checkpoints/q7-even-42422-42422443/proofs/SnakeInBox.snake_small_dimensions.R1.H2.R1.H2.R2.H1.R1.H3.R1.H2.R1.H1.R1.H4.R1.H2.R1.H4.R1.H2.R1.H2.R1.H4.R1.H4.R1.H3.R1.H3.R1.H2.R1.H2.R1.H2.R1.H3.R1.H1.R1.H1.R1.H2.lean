import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36038 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211609) (lf 127556637229126) (lf 155655)) (node (lf 6715398561535624495238) (lf 1026940570868416602) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 8855464088253328293964) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 7305586271203111387150) (lf 893027) (lf 893027))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904783) (lf 13690830892) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439694991) (lf 9372026978707803340900) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718383) (lf 6493947550754970746902) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925139) (lf 819754097153851444) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 8855473078959908634670) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272265) (lf 1022405086678351898) (lf 15101272265) (lf 15101272265)) (node (lf 1024123) (lf 120956614574106) (lf 1024123) (lf 1024123))) (node (node (lf 14832279693) (lf 13691314252) (lf 14832279693) (lf 14832279693)) (node (lf 68723570810925) (lf 9298122883533751631926) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025179297) (lf 1044959920737026108) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178789) (lf 107763280150566) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 1035953267681312868) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 8855464089352839921742) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 8117288046444081840142) (lf 1941675) (lf 1941675))) (node (node (lf 918813498284261508) (lf 113258623778860) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703057) (lf 16912449580) (lf 7583703057) (lf 7583703057)) (node (lf 15101173905) (lf 124809469067276) (lf 15101173905) (lf 15101173905)) (node (lf 974965) (lf 87970996813846) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 1080962875541815348) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 112162266251316) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1022425977802244128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054703836) (lf 8117414157129253093408) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 157231907782670) (lf 1026933971449659397) (lf 157231907782670) (lf 157231907782670)) (node (lf 4094107681) (lf 9298086856935755857978) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076773038304280644) (lf 1044959921408114758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457327) (lf 118759067680816) (lf 3457327) (lf 3457327)))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 1144052852743716988) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 126458870415456) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501029) (lf 122058542530574) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473615) (lf 131950455947308) (lf 3288473615) (lf 3288473615)) (node (lf 12282405043) (lf 1144046255204073516) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 124809469083662) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 1044939577221775382) (lf 2056403) (lf 2056403))) (node (node (lf 14563877013) (lf 1026920779524898870) (lf 14563877013) (lf 14563877013)) (node (lf 12416622745) (lf 8855419039062914973748) (lf 12416622745) (lf 12416622745)) (node (lf 16980353243) (lf 16845668388) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 127554087092256) (lf 3162371) (lf 3162371))) (node (node (lf 12013887651) (lf 15033475168) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 9298140900131284402234) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 78074720927756) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 8117450201319434911804) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187973) (lf 3449251) (lf 1187973) (lf 1187973)) (node (lf 1433647) (lf 12080021548) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 8855464093750886432854) (lf 15906480269) (lf 15906480269)) (node (lf 7584211023) (lf 6493974571253223391252) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812111379) (lf 11678048302) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 8855364992568851546158) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 15234924564) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 7231844337501482516506) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797005) (lf 963872583764852794) (lf 10805797005) (lf 10805797005)) (node (lf 105015911211163) (lf 8265060179407863906358) (lf 105015911211163) (lf 105015911211163)) (node (lf 9371954918371161194702) (lf 1022425978875985968) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260685) (lf 107763145932836) (lf 3260685) (lf 3260685))) (node (node (lf 1026919682161262724) (lf 16912539772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630687948871) (lf 119860458373196) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960348811304) (lf 999902480764993548) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3211591) (lf 122060556189788) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 127557845188696) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1135026961925505114) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 119860592590926) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 6493947546356924235790) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 131950455947269) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 1135019264605519916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893214409) (lf 9372081028500401651824) (lf 13893214409) (lf 13893214409)) (node (lf 13577312605488510992432) (lf 7305604289999667413014) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3691192343) (lf 927840488345157684) (lf 3691192343) (lf 3691192343)) (node (lf 31339772698647) (lf 9372080992216517935150) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388745191374922) (lf 1022438072027676698) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2072827) (lf 90170691190816) (lf 2072827) (lf 2072827))) (node (node (lf 990879889287708812) (lf 1035940073541779532) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16980091061) (lf 9371954895824997842998) (lf 16980091061) (lf 16980091061)) (node (lf 15101304993) (lf 16845865020) (lf 15101304993) (lf 15101304993)) (node (lf 3309861) (lf 855785096081768496) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3424613) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 1144039658604183652) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 123159664394326) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 90169483231246) (lf 1958059) (lf 1958059))) (node (node (lf 5301985295) (lf 360455) (lf 5301985295) (lf 5301985295)) (node (lf 97318457376912) (lf 1135024762163740716) (lf 97318457376912) (lf 97318457376912)) (node (lf 1080987069697327304) (lf 1022398488803180558) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 974947) (lf 855780696290361366) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 1144013270459334708) (lf 2214797333) (lf 2214797333)) (node (lf 828762948696850582) (lf 8855355988668131672116) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956382669815962) (lf 1044959918857977888) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9335178535360133824700) (lf 122058542678048) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 794657) (lf 1080977169192976462) (lf 794657) (lf 794657)) (node (lf 175925887434800) (lf 125356808634426) (lf 175925887434800) (lf 175925887434800)) (node (lf 130307766132933) (lf 124809469689944) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375413) (lf 127555160834096) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 927837185984806956) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458639373) (lf 131956697071716) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389500973) (lf 999907978457432078) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956877) (lf 139647037456428) (lf 9731956877) (lf 9731956877)) (node (lf 12550856883) (lf 7527091332868290822190) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 1022399588717477908) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 108861718052886) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 1135007169977434117) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446281242) (lf 9298185932829023305780) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16980353229) (lf 1130506871703568422) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 6936768495413189017636) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 15301910628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907571876035) (lf 9371954898024021098554) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071984270166999238) (lf 6493974566855176880140) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3350935) (lf 8117540273311982485564) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253521) (lf 3391869) (lf 1253521) (lf 1253521)) (node (lf 11142328842871013457934) (lf 1144013269854748716) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1504262753983479822) (lf 9298167939321234718810) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7449927727) (lf 7231862348601457147924) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 1008901982968873006) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 123156980039726) (lf 101716973740181) (lf 101716973740181)) (node (lf 972895731106496662) (lf 1022407285433204758) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798647) (lf 855780696558796826) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684845205) (lf 1026922978548154426) (lf 12684845205) (lf 12684845205)) (node (lf 9224218816401005428890) (lf 8855364996966898057270) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144037465621446862) (lf 1044959919931719728) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3195157) (lf 6936768496512700645414) (lf 3195157) (lf 3195157))) (node (node (lf 56628540137507) (lf 17046757502) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007083520195) (lf 131955086458956) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175145191) (lf 107761535320076) (lf 16175145191) (lf 16175145191)) (node (lf 3457357) (lf 8117459212916736180292) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 15571075176) (lf 1597573)) (node (lf 3825541159) (lf 1035951068523839584) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 131955220676686) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 7305604285601620901902) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 98964972404780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1080977167783411756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101190345) (lf 1022401787203895308) (lf 15101190345) (lf 15101190345)) (node (lf 16175194345) (lf 6051252714582900473878) (lf 16175194345) (lf 16175194345))) (node (node (lf 118209782161559) (lf 12080701492) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512780695877238806) (lf 102266661453876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388194831515674) (lf 16845586458) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072701) (lf 8117360113933724549152) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853150860) (lf 1135019265344110668) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200551866543) (lf 112162668904506) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 1859774) (lf 843875) (lf 843875)) (node (lf 3391789) (lf 7231970450385677025328) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155205) (lf 3424615) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 1135033558861054054) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 139652339056726) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 999895883829346318) (lf 2056363) (lf 2056363))) (node (node (lf 783705509597364358) (lf 119852807585797) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1080961229026295952) (lf 1080987063388209196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1080987069697294480) (lf 1022407284896333838) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 811059) (lf 8117396137233185439766) (lf 811059) (lf 811059))) (node (node (lf 5972959257) (lf 927841587856785462) (lf 5972959257) (lf 5972959257)) (node (lf 3825655861) (lf 119858847760436) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605901) (lf 1022413883442593828) (lf 68725718605901) (lf 68725718605901)) (node (lf 210015244730486) (lf 108862389141536) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 123156108083344) (lf 14362001413) (lf 123156108083344) (lf 123156108083344)) (node (lf 4765294659) (lf 139650460008506) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 15235514460) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 122058542874680) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598041) (lf 3506545) (lf 598041) (lf 598041)) (node (lf 33538393350157) (lf 1008901980485435436) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980293) (lf 138553901154406) (lf 13758980293) (lf 13758980293)) (node (lf 16175177933) (lf 120955809267726) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715085) (lf 819750798753185838) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 102266258800686) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 1022413882368851988) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 120956346138646) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627475) (lf 1144014369836744758) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559987) (lf 9372026952319524274228) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202833862875) (lf 1022435873809694758) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211529) (lf 96768029491236) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044227608580) (lf 15436128358) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412634141899923931268) (lf 8855473085556978401338) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 855774098549407756) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 120958896275516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1646745) (lf 3506557) (lf 1646745) (lf 1646745)) (node (lf 105015240155307) (lf 12482723884) (lf 105015240155307) (lf 105015240155307)) (node (lf 13893197967) (lf 9298185957018279116896) (lf 13893197967) (lf 13893197967)) (node (lf 16175194343) (lf 101165002326036) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 1035923580733145134) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 8855401021365870575662) (lf 103916265447573) (lf 103916265447573)) (node (lf 1549291054346977352) (lf 1022425977131155478) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16443449529) (lf 8117396139432208695322) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832607387) (lf 1080966174210916410) (lf 14832607387) (lf 14832607387)) (node (lf 4094124077) (lf 123157516910646) (lf 4094124077) (lf 4094124077)) (node (lf 193520556802136) (lf 1022420481854636088) (lf 193520556802136) (lf 193520556802136)) (node (lf 3326229) (lf 855785095410679846) (lf 3326229) (lf 3326229))) (node (node (lf 100616656707747) (lf 1026938371710943318) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023044291) (lf 8855401037858544992332) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257833) (lf 14899314700) (lf 15638257833) (lf 15638257833)) (node (lf 3457359) (lf 120959433146436) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 7046766629) (lf 1135030260326170720) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 9298122896727891165262) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 6493974567954688507918) (lf 1958125) (lf 1958125))) (node (node (lf 9887797105876965343236) (lf 102263507337260) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288719401) (lf 15033172012) (lf 3288719401) (lf 3288719401)) (node (lf 16174932113) (lf 124807321583628) (lf 16174932113) (lf 16174932113)) (node (lf 132507057856689) (lf 7231844335302459260950) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7896026202252887867526) (lf 1008905281503756340) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 8412553066105004310580) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733439131) (lf 1022418281220735008) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020088513050675216444) (lf 8117396142730743578656) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1812127759) (lf 963883579015348302) (lf 1812127759) (lf 1812127759)) (node (lf 139650796044470) (lf 9298077849736501100602) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859747) (lf 16845930564) (lf 1859747) (lf 1859747)) (node (lf 3522861) (lf 122058542809136) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3260777) (lf 1105927) (lf 1105927)) (node (lf 3959791659) (lf 1135039056419192944) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 131956025983066) (lf 14698537163) (lf 14698537163)) (node (lf 7584194661) (lf 8117414147233648443406) (lf 7584194661) (lf 7584194661))) (node (node (lf 927837190347636870) (lf 125353251864620) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3959857203) (lf 1144039658134208556) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 124807321600014) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 999902481436082198) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 963870384741597238) (lf 12416393367) (lf 12416393367)) (node (lf 12416639157) (lf 131953475846196) (lf 12416639157) (lf 12416639157)) (node (lf 139103322218715) (lf 1022435873675477028) (lf 139103322218715) (lf 139103322218715)) (node (lf 140204511707358) (lf 8560280130087163756576) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 11476967587) (lf 14630821978) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 9298122885732774887482) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 15571116136) (lf 1892455) (lf 1892455)) (node (lf 3227961) (lf 14899675192) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 1144009971319816236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906480325) (lf 139654889193596) (lf 15906480325) (lf 15906480325)) (node (lf 1135039063399366860) (lf 5682272796012252938260) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1319057) (lf 927837185984806917) (lf 1319057) (lf 1319057)) (node (lf 33538930286613) (lf 8265060175009817395246) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881991) (lf 1022424877485293588) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007221) (lf 6051252716781923729434) (lf 2007221) (lf 2007221))) (node (node (lf 14698373275) (lf 927843786880041018) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648923) (lf 8855274924974350483510) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245099727) (lf 846773493613166640) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326217) (lf 103365099356196) (lf 3326217) (lf 3326217))) (node (node (lf 125906229469349) (lf 16107233392) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 113263388508236) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 8117360102938608271372) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227973) (lf 13154893892) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1812045835) (lf 3408255) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155279) (lf 1026922976333217836) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845519) (lf 9372026976508780085344) (lf 16040845519) (lf 16040845519)) (node (lf 17114718439) (lf 8117450179329202356244) (lf 17114718439) (lf 17114718439))) (node (node (lf 1243006692703223812) (lf 1135002772535476270) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 103915996881045) (lf 8855446057362144362542) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549291054346862616) (lf 124809469149206) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 16376332472) (lf 12751945754) (lf 16376332472) (lf 16376332472))) (node (node (lf 12684894349) (lf 1144016568994218042) (lf 12684894349) (lf 12684894349)) (node (lf 68723570860077) (lf 138550679928886) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212121) (lf 124807321976892) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359007) (lf 103365233573926) (lf 3359007) (lf 3359007))) (node (node (lf 100617059360931) (lf 1144031962157006934) (lf 100617059360931) (lf 100617059360931)) (node (lf 8486466154191170060422) (lf 9298140910026889052236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 6493929531958414721038) (lf 16175145161) (lf 16175145161)) (node (lf 3424599) (lf 118760544075846) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155659) (lf 3227993) (lf 999920078051573848) (lf 155659)) (node (lf 8486285992611741450374) (lf 1035947770123173978) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 9298185946023162839116) (lf 5973286983) (lf 5973286983)) (node (lf 1007725) (lf 8117243010447808053262) (lf 1007725) (lf 1007725))) (node (node (lf 11476770955) (lf 9060057093) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 981896874993221676) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439662223) (lf 9372081021903331885156) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040714415) (lf 6936669408524805292054) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147957909) (lf 837768495663366196) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 9298194936729743179822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272217) (lf 1022413882771505178) (lf 15101272217) (lf 15101272217)) (node (lf 1040507) (lf 14899429402) (lf 1040507) (lf 1040507))) (node (node (lf 14832607381) (lf 981896878013235276) (lf 14832607381) (lf 14832607381)) (node (lf 12685107381) (lf 8265123229802647207990) (lf 12685107381) (lf 12685107381)) (node (lf 15101321377) (lf 1130531062436134972) (lf 15101321377) (lf 15101321377)) (node (lf 3195173) (lf 118758396592166) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 1080989263820882020) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 9298185947122674466894) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 999887087736193038) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 113258757996588) (lf 1171471) (lf 1171471)) (node (lf 91882494582086001678942224) (lf 17046683692) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174915729) (lf 1044959917515800588) (lf 16174915729) (lf 16174915729)) (node (lf 958563) (lf 855774099220496406) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 1080962875676033076) (lf 2214797335) (lf 2214797335)) (node (lf 105015642742935) (lf 8043699249423435006004) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 1022435873407041568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054703804) (lf 999902482107170848) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1318945) (lf 1026933973664432206) (lf 1318945) (lf 1318945)) (node (lf 4094042145) (lf 117660227125306) (lf 4094042145) (lf 4094042145)) (node (lf 107598678076773038304280612) (lf 15235334214) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522863) (lf 999920075367219248) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1171591) (lf 3539307) (lf 1171591) (lf 1171591)) (node (lf 11745452171) (lf 1144052852877934716) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 131956428636256) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 12751847438) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 138547391594540) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 1144052852273938476) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 1044959917650018318) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 12751912982) (lf 2056371) (lf 2056371))) (node (node (lf 12416458905) (lf 1035927978779656246) (lf 12416458905) (lf 12416458905)) (node (lf 833265998702641304) (lf 9298167918430513791028) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 139103322218701) (lf 1022413883576811558) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195139) (lf 6789149506826970382372) (lf 3195139) (lf 3195139))) (node (node (lf 8338730055520019054755) (lf 15033171975) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953832472922519257092) (lf 8412724206189379584058) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777095) (lf 7231790286609372577804) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 999906882032795708) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253509) (lf 3187075) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 1008905279020367916) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 9298239994716249522262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 855771900062990356) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812127763) (lf 963865983540641797) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 9298086850338686091310) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 16845537300) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 8117288053041151606810) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684894363) (lf 963872583899070522) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150620029098) (lf 8412634131997808754742) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708973774) (lf 1022435874480783408) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293453) (lf 108862657576996) (lf 3293453) (lf 3293453))) (node (node (lf 1026919682362613892) (lf 17046683653) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 98530627489893313900199942) (lf 123158993305676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960214593576) (lf 103363488743436) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3260743) (lf 14765506652) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1044957174105440348) (lf 1138821)) (node (lf 1384489) (lf 1144034161046044762) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 123159127523406) (lf 7047159881) (lf 7047159881)) (node (lf 1007727) (lf 6936669404126758780942) (lf 1007727) (lf 1007727))) (node (node (lf 13624270987) (lf 138547525812229) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1144026463994478636) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101190349) (lf 1022395190134030348) (lf 15101190349) (lf 15101190349)) (node (lf 1657386792662171696) (lf 8117261029244364079126) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3691175955) (lf 12080021509) (lf 3691175955) (lf 3691175955)) (node (lf 11437512781245968695334) (lf 7527091336166825705524) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12765696388745191374874) (lf 138003608715290) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2089211) (lf 6936723457217891975200) (lf 2089211) (lf 2089211))) (node (node (lf 990895282853200020) (lf 1080976069681348684) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 138551150198964) (lf 8486529194683838267446) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101272225) (lf 124809066823768) (lf 15101272225) (lf 15101272225)) (node (lf 3162407) (lf 999900284157624368) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3457381) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 1144039658738401380) (lf 12416524453) (lf 12416524453)) (node (lf 5302214667) (lf 125358687682646) (lf 5302214667) (lf 5302214667)) (node (lf 1859787) (lf 91268994875406) (lf 1859787) (lf 1859787))) (node (node (lf 81605370723237347941498886) (lf 1105964) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131953275027624) (lf 1080983764853276716) (lf 131953275027624) (lf 131953275027624)) (node (lf 1008919579920498832) (lf 1022399588314824718) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 974931) (lf 8117360108436166410262) (lf 974931) (lf 974931))) (node (node (lf 3825410069) (lf 837769595174993974) (lf 3825410069) (lf 3825410069)) (node (lf 855785096552431766) (lf 9298077846437966217268) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1810525) (lf 15235022880) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 12751994912) (lf 2089087) (lf 2089087))) (node (node (lf 6509830169) (lf 1080977169327194190) (lf 6509830169) (lf 6509830169)) (node (lf 175925887434784) (lf 126456320278586) (lf 175925887434784) (lf 175925887434784)) (node (lf 134705812644005) (lf 1044959922616074328) (lf 134705812644005) (lf 134705812644005)) (node (lf 3424565) (lf 855787295641927736) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204817) (lf 3441009) (lf 204817) (lf 204817)) (node (lf 26941055131661) (lf 11677319212) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285601153092) (lf 138553766936676) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315497005) (lf 108861181181966) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715087) (lf 810743593928343557) (lf 10805715087) (lf 10805715087)) (node (lf 12282388643) (lf 7896026214343152943150) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 1022405086275698708) (lf 48934106488855) (lf 48934106488855)) (node (lf 1126034062429536434) (lf 118757322850326) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 6107127827) (lf 1135007170581987382) (lf 6107127827) (lf 6107127827)) (node (lf 11585104750433446215706) (lf 9371972909123995729972) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1135030266232520908) (lf 124807321796646) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3547567) (lf 855780697229885476) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 8855464078357723643962) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071984270166999206) (lf 855771899526119436) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3375425) (lf 118759872987196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1384593) (lf 3416479) (lf 1384593) (lf 1384593)) (node (lf 11142328842871013425166) (lf 837769590141796396) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12322920480632667160590) (lf 9298239996915272777818) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735119) (lf 6936768486617095995412) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161191059) (lf 1008901983103090734) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995749) (lf 131953073193006) (lf 103915996995749) (lf 103915996995749)) (node (lf 999917878962077846) (lf 1022408384944848918) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 7986667575) (lf 8117360110635189665818) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832328853) (lf 1035930177802911802) (lf 14832328853) (lf 14832328853)) (node (lf 9224227823600260169882) (lf 9298086854736732602422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144036915530088654) (lf 11811971120) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227925) (lf 8117360117232259432486) (lf 3227925) (lf 3227925))) (node (node (lf 56628540203047) (lf 981902375437156438) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 138552156323916) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 108861046964236) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490125) (lf 108864805060676) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 1035951068658057312) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 138552290541646) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 8117261024846317568014) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 98965106622508) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1135020364117164076) (lf 1450033) (lf 1450033)) (node (lf 16174932169) (lf 1022405085738827788) (lf 16174932169) (lf 16174932169)) (node (lf 132507192074417) (lf 6493974572352735019030) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782145171) (lf 963869285229969460) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 7896044232040197341236) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350227) (lf 1022407286104293408) (lf 122610379350227) (lf 122610379350227)) (node (lf 68727329366109) (lf 999895885037305888) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214813719) (lf 1144026464464650316) (lf 2214813719) (lf 2214813719)) (node (lf 140200551833775) (lf 7896125300132025040954) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876195) (lf 2056382) (lf 1876195) (lf 1876195)) (node (lf 3440941) (lf 999902483180912688) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1220741) (lf 3457383) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 1135033558995271782) (lf 15637881001) (lf 15637881001)) (node (lf 14698520779) (lf 123159932829786) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 96766553096206) (lf 1663147) (lf 1663147))) (node (node (lf 927820697673220230) (lf 119855693643820) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 131953274978448) (lf 1135030259721961516) (lf 131953274978448) (lf 131953274978448)) (node (lf 1080987069563076752) (lf 1022408384407977998) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 679987) (lf 101165136543766) (lf 679987) (lf 679987))) (node (node (lf 5973155865) (lf 12214255621) (lf 5973155865) (lf 5973155865)) (node (lf 3825639465) (lf 123157382692916) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057741) (lf 1022418281489170468) (lf 68725987057741) (lf 68725987057741)) (node (lf 210015244730478) (lf 8117540257918819696672) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 2617548835) (lf 14362386518) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 8265105217603160948794) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 16846127196) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424567) (lf 12752191544) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598057) (lf 3539313) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 1035923578652311596) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832738507) (lf 139653412798566) (lf 14832738507) (lf 14832738507)) (node (lf 16980484325) (lf 1044957168870948878) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456909) (lf 837765197128482862) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 8855274920576303972398) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110882003) (lf 1022418280415428628) (lf 122610110882003) (lf 122610110882003)) (node (lf 7852564533) (lf 1044957169407819798) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111123) (lf 1144014369970962486) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559979) (lf 9372080995515052818484) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025162959) (lf 15235072038) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227913) (lf 101166076067876) (lf 3227913) (lf 3227913))) (node (node (lf 99517145063587) (lf 15436144742) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026930679425286276) (lf 9298239979323086733370) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 999889286625263628) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522881) (lf 1044957171957956668) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646761) (lf 3539325) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 963872580610506796) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966972615) (lf 9371972933313251541088) (lf 14966972615) (lf 14966972615)) (node (lf 17114734831) (lf 103364025614356) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013756563) (lf 1080959575597105157) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 9298122879135705120814) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438467608) (lf 1022435872735952918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 15638143161) (lf 103364428267546) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805747853) (lf 1135009369605242938) (lf 10805747853) (lf 10805747853)) (node (lf 8389107771) (lf 125356540198966) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401323098144) (lf 124807321944120) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162391) (lf 7231952430489609371686) (lf 3162391) (lf 3162391))) (node (node (lf 100617059377319) (lf 1026938371845161046) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023109831) (lf 8265123241897275113548) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145189) (lf 5682263785514463297550) (lf 16175145189) (lf 16175145189)) (node (lf 3490127) (lf 127556503011396) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 1135030260460388448) (lf 3825606697) (lf 3825606697)) (node (lf 1777865) (lf 9298140911126400680014) (lf 1777865) (lf 1777865)) (node (lf 1941731) (lf 6936696425724523053070) (lf 1941731) (lf 1941731))) (node (node (lf 9887797121270128132100) (lf 102263641554988) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288719377) (lf 15301640236) (lf 3288719377) (lf 3288719377)) (node (lf 15101173961) (lf 1022425976460066828) (lf 15101173961) (lf 15101173961)) (node (lf 16175177905) (lf 7969714098252183502870) (lf 16175177905) (lf 16175177905))) (node (node (lf 963870386017198214) (lf 1026919680013271092) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107859607) (lf 8855274923874838855732) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 1022420480244023328) (lf 122610245066955) (lf 122610245066955)) (node (lf 14020088513050138345532) (lf 999900283083882528) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 157232310468630) (lf 981897977524863054) (lf 157232310468630) (lf 157232310468630)) (node (lf 139650796044462) (lf 113262180548666) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876069) (lf 1022435875957178438) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 12752126000) (lf 3359023) (lf 3359023)))) (node (node (node (lf 122887) (lf 3309929) (lf 122887) (lf 122887)) (node (lf 3020251147) (lf 1135039056553410672) (lf 3020251147) (lf 3020251147)) (node (lf 13893197963) (lf 138553095848026) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 999902480899211278) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 126452763508780) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1080990361923141676) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 1022425976594284558) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 103364159832086) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 981884783251111990) (lf 14563877015) (lf 14563877015)) (node (lf 12416639145) (lf 138550545711156) (lf 12416639145) (lf 12416639145)) (node (lf 15101305051) (lf 1022438072698765348) (lf 15101305051) (lf 15101305051)) (node (lf 140204511707326) (lf 120957017227296) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 12013838499) (lf 14630469639) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 9371909862027747311674) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 16846225512) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309881) (lf 122058542907452) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253511) (lf 3506547) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 837768490630152236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758931085) (lf 9298167937122211463254) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 5903633724897170210836) (lf 1957999) (lf 1957999))) (node (node (lf 1450129) (lf 927837189676056622) (lf 1450129) (lf 1450129)) (node (lf 31339638464533) (lf 8855355985369596788782) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 1022425976996937748) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549861) (lf 6493974574551758274586) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073868939) (lf 12482723845) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916399583387) (lf 9297996782744185028662) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202699612375) (lf 1022420481317765168) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178765) (lf 882809991575666724) (lf 3178765) (lf 3178765))) (node (node (lf 810740302977712260) (lf 16912449541) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 56630151028807) (lf 8855365009061525962828) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227529) (lf 999895883695128588) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260741) (lf 1044943977952641094) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033271307) (lf 3441023) (lf 5033271307) (lf 5033271307)) (node (lf 131404458762415) (lf 1080966172666970156) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966972559) (lf 9372081019704308629600) (lf 14966972559) (lf 14966972559)) (node (lf 16040911055) (lf 108861583835156) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 1135002772669693998) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 9298167915131978907694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272279) (lf 1044959918186889238) (lf 15101272279) (lf 15101272279)) (node (lf 134155989614776) (lf 999907979262738458) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 14832377997) (lf 13690830853) (lf 14832377997) (lf 14832377997)) (node (lf 4094074925) (lf 139650191573046) (lf 4094074925) (lf 4094074925)) (node (lf 15101321437) (lf 1022425979681292348) (lf 15101321437) (lf 15101321437)) (node (lf 3408159) (lf 882809991709884454) (lf 3408159) (lf 3408159))) (node (node (lf 127005338427555) (lf 1008926172224684122) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 8412724216084984234060) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175145129) (lf 6936651389728249266190) (lf 16175145129) (lf 16175145129)) (node (lf 3473751) (lf 999920076843614278) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 286731) (lf 3277145) (lf 120960775323736) (lf 286731)) (node (lf 8486322021408760414342) (lf 1080983766396960858) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028807) (lf 9298239989218691383372) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 999881590177972238) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 95666571689989) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 1008918473160097836) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491791) (lf 9298240003512342544486) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 855768601662275606) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 918833288956182580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 9298239972726016966702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008925627905540248) (lf 1022420479841370138) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007707) (lf 6493992592248802672672) (lf 1007707) (lf 1007707))) (node (node (lf 14832607373) (lf 1008918475777507404) (lf 14832607373) (lf 14832607373)) (node (lf 139100906021045) (lf 9298140897932261146678) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305049) (lf 12617277500) (lf 15101305049) (lf 15101305049)) (node (lf 3227941) (lf 120957419880486) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 12416524455) (lf 1135032459349426276) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 9298239990318203011150) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 87970459942926) (lf 2056431) (lf 2056431))) (node (node (lf 5301739535) (lf 360453) (lf 5301739535) (lf 5301739535)) (node (lf 132503030849705) (lf 1008923970718318636) (lf 132503030849705) (lf 132503030849705)) (node (lf 16175079625) (lf 15234859020) (lf 16175079625) (lf 16175079625)) (node (lf 958547) (lf 999889287296352278) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 1135006071070359604) (lf 3825410071) (lf 3825410071)) (node (lf 855785096552530086) (lf 8265060178308352278580) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9224371956933029609626) (lf 1022438072430329888) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548161054572732) (lf 103364830920736) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 270361) (lf 1026933973798649934) (lf 270361) (lf 270361)) (node (lf 3825606689) (lf 119859250413626) (lf 3825606689) (lf 3825606689)) (node (lf 107598382910851810972958756) (lf 16845946950) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244337) (lf 120958090969136) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 810743593928343596) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 138553498501216) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 107761669537806) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 138547525812268) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 8855247898978539700270) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 15234875406) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 107762206408726) (lf 1859795) (lf 1859795))) (node (node (lf 14563942553) (lf 1080963975053443126) (lf 14563942553) (lf 14563942553)) (node (lf 1531963) (lf 9371954894725486215220) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 1022418281623388198) (lf 15101305037) (lf 15101305037)) (node (lf 3416479) (lf 855775199671664676) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 15033491552) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 8855446063959214129210) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 82472767504396) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506491) (lf 107764756545596) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384581) (lf 3219847) (lf 1384581) (lf 1384581)) (node (lf 11142049619144025096206) (lf 1080962874132037676) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1695823) (lf 9372026971011221946454) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 7969714097152671875092) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 963865986829303854) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447603) (lf 117659421818926) (lf 103916265447603) (lf 103916265447603)) (node (lf 999917878962176198) (lf 1022401787874983958) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8523800631) (lf 999887088541499418) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832378011) (lf 981886982274367546) (lf 14832378011) (lf 14832378011)) (node (lf 9224227824150620029082) (lf 9298077847537477845046) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144037465621479638) (lf 1022438073504071728) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244303) (lf 999920074561912868) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 17046741118) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 125358016593996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 12751831052) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293511) (lf 1818814) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 14899970140) (lf 1204357)) (node (lf 2751782949) (lf 1026943869269082208) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 125358150811726) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 855768601125404686) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 95666437472300) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 13825065004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174932173) (lf 1022398488668962828) (lf 16174932173) (lf 16174932173)) (node (lf 1657386792662138928) (lf 999883789738131478) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5838921751) (lf 12080685108) (lf 5838921751) (lf 5838921751)) (node (lf 11437512781245968695318) (lf 9297978767246163886132) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12765696388745191309338) (lf 1044959918455324698) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056411) (lf 91270202834976) (lf 2056411) (lf 2056411))) (node (node (lf 990895282853200012) (lf 1080976069815566412) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105015911309487) (lf 9298194941127789690934) (lf 105015911309487) (lf 105015911309487)) (node (lf 1013431976714764448) (lf 15235530942) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309863) (lf 101166881374256) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3359079) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 1080990363332509798) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 131955757547606) (lf 6107521035) (lf 6107521035)) (node (lf 1859755) (lf 855780695753490446) (lf 1859755) (lf 1859755))) (node (node (lf 96216999387275) (lf 117656670355500) (lf 96216999387275) (lf 96216999387275)) (node (lf 1080961229026295952) (lf 1135026961187029036) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1080977173958426768) (lf 1022401787338113038) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 974899) (lf 999895884366217238) (lf 974899) (lf 974899))) (node (node (lf 5972893717) (lf 837769595309211702) (lf 5972893717) (lf 5972893717)) (node (lf 855784546461073558) (lf 113261777895476) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555817037) (lf 16845635616) (lf 53332555817037) (lf 53332555817037)) (node (lf 1720444884832141422) (lf 8117450185926272122912) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 15100813465) (lf 1135020364721520718) (lf 15100813465) (lf 15100813465)) (node (lf 175925887369248) (lf 131953878499386) (lf 175925887369248) (lf 175925887369248)) (node (lf 128108474179749) (lf 15235481688) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 999902483717783608) (lf 3473717) (lf 3473717)))) (node (node (node (lf 335889) (lf 3457393) (lf 335889) (lf 335889)) (node (lf 33538393350181) (lf 963865983540641836) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124496039062568972) (lf 139653278580836) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177957) (lf 118756785979406) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456911) (lf 810743599364210734) (lf 11879456911) (lf 11879456911)) (node (lf 12282388627) (lf 8043600166933097791534) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419557713788998) (lf 1022407285298987028) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007157) (lf 999920073622388758) (lf 2007157) (lf 2007157))) (node (node (lf 6107127819) (lf 1135007169977434119) (lf 6107127819) (lf 6107127819)) (node (lf 94905178115550791936065562) (lf 9371981916323250487348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123710025195735) (lf 1022424878693253158) (lf 123710025195735) (lf 123710025195735)) (node (lf 3383707) (lf 8117360116132747804708) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 15301927012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 9298185936127558189114) (lf 125907840344261) (lf 125907840344261)) (node (lf 1044962122311188646) (lf 8117288045344570212364) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3408193) (lf 999920076172525628) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646737) (lf 3441021) (lf 1646737) (lf 1646737)) (node (lf 11142328842320922066958) (lf 12214255660) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 13893198023) (lf 9372081016405773746266) (lf 13893198023) (lf 13893198023)) (node (lf 8523735087) (lf 855780696156143636) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 1026916379263352837) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995733) (lf 138550143057966) (lf 103915996995733) (lf 103915996995733)) (node (lf 999917328870719638) (lf 1022413882503069718) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443580633) (lf 999895884634652698) (lf 16443580633) (lf 16443580633))) (node (node (lf 12684845197) (lf 1035930177937129530) (lf 12684845197) (lf 12684845197)) (node (lf 1548349) (lf 117659958689846) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 15235153968) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 8560081975002093977638) (lf 3277077) (lf 3277077))) (node (node (lf 88858040197222780681601030) (lf 1008923973201428566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393151171) (lf 139651667968076) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789404841) (lf 118756651761676) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359055) (lf 8117540277710028996676) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 1080987064797626464) (lf 3288670245) (lf 3288670245)) (node (lf 1646789) (lf 139651802185806) (lf 1646789) (lf 1646789)) (node (lf 614443) (lf 84671925010446) (lf 614443) (lf 614443))) (node (node (lf 42334217707533) (lf 100064484048940) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719405) (lf 14362001452) (lf 3288719405) (lf 3288719405)) (node (lf 16175079631) (lf 1022413881831981068) (lf 16175079631) (lf 16175079631)) (node (lf 16175194289) (lf 6936696430122569564182) (lf 16175194289) (lf 16175194289))) (node (node (lf 819738705199775878) (lf 963869285364187188) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107957911) (lf 8043618184630142189620) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350219) (lf 1022408385615937568) (lf 122610379350219) (lf 122610379350219)) (node (lf 14020088513050675347548) (lf 96767761055776) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214813711) (lf 13825064965) (lf 2214813711) (lf 2214813711)) (node (lf 105015844192430) (lf 8412634134196832010298) (lf 105015844192430) (lf 105015844192430)) (node (lf 1892579) (lf 1022425980218163268) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 103365904662576) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1351813) (lf 3506535) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 1144040758115811430) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 125358956118106) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 8117396132835138928654) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842263877932630150) (lf 119855827861548) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 1144037459110920236) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1022413881966198798) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 855787293360226326) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893333) (lf 12214902838) (lf 10268893333) (lf 10268893333)) (node (lf 11511025036863824265240) (lf 125356405981236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1567305453124927564) (lf 1022420480512458788) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 1720444884832141422) (lf 118757993938976) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2886000675) (lf 14362402902) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 8412679170193105797178) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1859806) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473719) (lf 999920075904090168) (lf 3473719) (lf 3473719)))) (node (node (node (lf 79791760605869320014184452) (lf 3359091) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 59926403915789) (lf 1080959575597105196) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980237) (lf 138554572243056) (lf 13758980237) (lf 13758980237)) (node (lf 15906676941) (lf 14899331086) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187981) (lf 837765197262700590) (lf 1187981) (lf 1187981)) (node (lf 1482805) (lf 9371783754641110941742) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 1022420479438716948) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072821) (lf 14899396630) (lf 2072821) (lf 2072821))) (node (node (lf 12550627467) (lf 918836587491065914) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 102266795671606) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 16845684774) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 8117414159328276348964) (lf 3260681) (lf 3260681))) (node (node (lf 125905424130211) (lf 16107044869) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026932878448541828) (lf 9372026955618059157562) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498665) (lf 90169349013516) (lf 57731273498665) (lf 57731273498665)) (node (lf 3547567) (lf 14899707964) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 981886979388424236) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040714439) (lf 8855473106447699329120) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 1044939577087557652) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 1080959577006932014) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025317) (lf 8855419035764380090414) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549291054346977304) (lf 1022438071759241238) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16376463576) (lf 990896381961666586) (lf 16376463576) (lf 16376463576))) (node (node (lf 12684894357) (lf 1135009369739460666) (lf 12684894357) (lf 12684894357)) (node (lf 33539064504365) (lf 126456051843126) (lf 33539064504365) (lf 33539064504365)) (node (lf 193520556802080) (lf 15235219512) (lf 193520556802080) (lf 193520556802080)) (node (lf 3211543) (lf 8560118003799113007142) (lf 3211543) (lf 3211543))) (node (node (lf 127005338443943) (lf 1080981565829988357) (lf 127005338443943) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 8412697194487219961932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241481) (lf 81373390077966) (lf 15638241481) (lf 15638241481)) (node (lf 3539279) (lf 8117540278809540624454) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 1144037459580928096) (lf 7046832169) (lf 7046832169)) (node (lf 1908937) (lf 8855446074954330406990) (lf 1908937) (lf 1908937)) (node (lf 2056429) (lf 855771899660337166) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270329483268) (lf 112155286667269) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703087) (lf 15435874348) (lf 7583703087) (lf 7583703087)) (node (lf 16174915785) (lf 1022435872064864268) (lf 16174915785) (lf 16174915785)) (node (lf 16175145137) (lf 8117288050842128351254) (lf 16175145137) (lf 16175145137))) (node (node (lf 963870385950048390) (lf 1035926879268028468) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642841255) (lf 9297996781644673400884) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 124807321747488) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852565098911132447113276) (lf 101165807632416) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 157232310468622) (lf 1008919575154917454) (lf 157232310468622) (lf 157232310468622)) (node (lf 139650796011694) (lf 8412643141396086767674) (lf 139650796011694) (lf 139650796011694)) (node (lf 64328477483045) (lf 1022438074980466758) (lf 64328477483045) (lf 64328477483045)) (node (lf 3408175) (lf 107763951239216) (lf 3408175) (lf 3408175)))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 1144046255204073477) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 139652607492186) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 103363622961166) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140973581) (lf 126452897726508) (lf 1140973581) (lf 1140973581)) (node (lf 3959840803) (lf 1144040757645852716) (lf 3959840803) (lf 3959840803)) (node (lf 14698602707) (lf 1022435872199081998) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 990896381693231126) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 1008906381015384118) (lf 10805780629) (lf 10805780629)) (node (lf 12416639129) (lf 139650057355316) (lf 12416639129) (lf 12416639129)) (node (lf 139103053766861) (lf 1044959919126413348) (lf 139103053766861) (lf 139103053766861)) (node (lf 140204511576254) (lf 1044957170078908448) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 11476983971) (lf 14630838362) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 8412697184591615311930) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 5903597691702104670220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 1044939579771912252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384583) (lf 3539315) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 918833285130780716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906611405) (lf 9371954913417183887446) (lf 15906611405) (lf 15906611405)) (node (lf 7584211047) (lf 7969669061156398088212) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 11677319173) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 9298077843139431333934) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1022435872601735188) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 6936696432321592819738) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983751221386) (lf 12483338298) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276715) (lf 9371783759039157452854) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699612367) (lf 104465416609840) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195149) (lf 990896382632755236) (lf 3195149) (lf 3195149))) (node (node (lf 1026913085091496068) (lf 16912523388) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630687899719) (lf 9298086866831360507980) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227497) (lf 96766418878476) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342661) (lf 122060287754328) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1812062219) (lf 3473791) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221903) (lf 1135009369000722476) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 9298194966416557129828) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 120956211920916) (lf 16040911023) (lf 16040911023))) (node (node (lf 1243022086067363844) (lf 1144009971790233646) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 9002857885867424759972) (lf 8855464071760653877294) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 15234940950) (lf 14564384969) (lf 14564384969)) (node (lf 15571026104) (lf 118757591285786) (lf 15571026104) (lf 15571026104))) (node (node (lf 14832607393) (lf 13691297868) (lf 14832607393) (lf 14832607393)) (node (lf 8389107765) (lf 8265105215404137693238) (lf 8389107765) (lf 8389107765)) (node (lf 123710025212065) (lf 1130512370738184252) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490079) (lf 122058542727206) (lf 3490079) (lf 3490079))) (node (node (lf 127005875298467) (lf 1008926172358901850) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 8486511192379956658252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855486620552901755048) (lf 855766402102116366) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490135) (lf 120959567364166) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286739) (lf 3293529) (lf 14899937368) (lf 286739)) (node (lf 8486322024707362447494) (lf 1135026961791287386) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973286981) (lf 117661569302606) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 82472901722126) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 1105925) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 1080976068271767596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092016033906830) (lf 9372081023002843512934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171752) (lf 7231817313704694988822) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1237015) (lf 927840488210939956) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 9372026949020989390894) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 124807321698330) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 855774099891585056) (lf 1007675) (lf 1007675))) (node (node (lf 846764701211852940) (lf 1026932874152804428) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16980091067) (lf 9298167919530025418806) (lf 16980091067) (lf 16980091067)) (node (lf 123709890961569) (lf 15235252284) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260709) (lf 14899527718) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1144039658134208517) (lf 15637749927) (lf 15637749927)) (node (lf 5302214723) (lf 119861129461846) (lf 5302214723) (lf 5302214723)) (node (lf 1958091) (lf 6493992582353198022670) (lf 1958091) (lf 1958091))) (node (node (lf 5301723147) (lf 1089580) (lf 5301723147) (lf 5301723147)) (node (lf 132503030849681) (lf 1080981565829988396) (lf 132503030849681) (lf 132503030849681)) (node (lf 16175079569) (lf 16845471756) (lf 16175079569) (lf 16175079569)) (node (lf 958515) (lf 91269531746326) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 1144013270325116980) (lf 5972893719) (lf 5972893719)) (node (lf 855785096552530070) (lf 8412634130898297126964) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9224362949183415074970) (lf 124809469231136) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1139548160517701820) (lf 990896382364319776) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 270353) (lf 1080977167783411717) (lf 270353) (lf 270353)) (node (lf 1441184869865881632) (lf 123157785346106) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076771388835266596) (lf 1022438076188426328) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309873) (lf 14899609648) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 918829986595848236) (lf 12550758539) (lf 12550758539)) (node (lf 51132458688525) (lf 139653010145376) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501005) (lf 8117459183229922230286) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288604689) (lf 139646903238700) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 9371756733043346669614) (lf 12148170899) (lf 12148170899)) (node (lf 981902380672499858) (lf 16845488142) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859763) (lf 8117459187627968741398) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 1080963975187660854) (lf 14564139161) (lf 14564139161)) (node (lf 11585104750433446281258) (lf 8486529193584326639668) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 16980386013) (lf 1022420480646676518) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 91270471270436) (lf 3482023) (lf 3482023))) (node (node (lf 55528894341157) (lf 15301640197) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940559313576148996) (lf 9298167921729048674362) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 6051252709085342334988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522875) (lf 108864268189756) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646725) (lf 3375485) (lf 1646725) (lf 1646725)) (node (lf 11142328842871013457958) (lf 1135006070465789996) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1504262753983479878) (lf 8855446081551400173658) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 7449927759) (lf 87970862596116) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 981880385338818606) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 119858445107246) (lf 101716973740197) (lf 101716973740197)) (node (lf 999917878962176150) (lf 1022405086409916438) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986798679) (lf 87971265249306) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094669) (lf 1008908580038639674) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150619963546) (lf 113261912113206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1144037465621479630) (lf 124809469362224) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178773) (lf 120957285662756) (lf 3178773) (lf 3178773))) (node (node (lf 56628540153895) (lf 17046683655) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821732469624815622) (lf 126457528238156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257893) (lf 8117450174931155845132) (lf 15638257893) (lf 15638257893)) (node (lf 3342663) (lf 15570813032) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 127558113624156) (lf 1335429)) (node (lf 3288670247) (lf 1026943869403299936) (lf 3288670247) (lf 3288670247)) (node (lf 1646791) (lf 126457662455886) (lf 1646791) (lf 1646791)) (node (lf 909355) (lf 7231817309306648477710) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 95666571690028) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 1008919572671741996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893214353) (lf 1022399588180606988) (lf 13893214353) (lf 13893214353)) (node (lf 1657386792527921200) (lf 84672461881366) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 84023517546404981246148614) (lf 12080021511) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512781245968597014) (lf 7527109350565335220276) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584816600607743361050) (lf 15234973722) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056379) (lf 855780696961450016) (lf 2056379) (lf 2056379))) (node (node (lf 990895282450497676) (lf 1135019265209892940) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 140200551866551) (lf 9298239977124063477814) (lf 140200551866551) (lf 140200551866551)) (node (lf 827491) (lf 127558584090728) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 855787295105056816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 565253) (lf 3408231) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 1080990363466727526) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 138552827412566) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 8117360104038119899150) (lf 2056395) (lf 2056395))) (node (node (lf 113811198697611) (lf 117656804573228) (lf 113811198697611) (lf 113811198697611)) (node (lf 131953275027600) (lf 1035951066443415596) (lf 131953275027600) (lf 131953275027600)) (node (lf 1080987069697327248) (lf 1022405085873045518) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 811091) (lf 96767089967126) (lf 811091) (lf 811091))) (node (node (lf 3825475609) (lf 927841587722567734) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 1022408385884373028) (lf 68725987057755) (lf 68725987057755)) (node (lf 1720444884832141422) (lf 107762877497376) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 15100813457) (lf 1135020364855738446) (lf 15100813457) (lf 15100813457)) (node (lf 175925618933792) (lf 138550948364346) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074085041039229124) (lf 16846094424) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359031) (lf 103366441533496) (lf 3359031) (lf 3359031)))) (node (node (node (lf 598033) (lf 3482023) (lf 598033) (lf 598033)) (node (lf 26941055082509) (lf 981880382318559276) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 131956831289446) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980517101) (lf 999920073085517838) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187983) (lf 819750798618968110) (lf 1187983) (lf 1187983)) (node (lf 12550824099) (lf 9297978763947629002798) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788950) (lf 1022408384810631188) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566565) (lf 8560280124589605617686) (lf 8389566565) (lf 8389566565))) (node (node (lf 6107389979) (lf 1135007170716205110) (lf 6107389979) (lf 6107389979)) (node (lf 11585104749883086422042) (lf 9298239976024551850036) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195727) (lf 1022425978204897318) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178761) (lf 999895885305741348) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044026257412) (lf 15435874309) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 918844288368394372) (lf 9371972912422530613306) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071983720075411622) (lf 87970325725196) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473729) (lf 8560280145480326545468) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1384601) (lf 3473789) (lf 1384601) (lf 1384601)) (node (lf 97318524510375) (lf 918836583665713196) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966972619) (lf 8855464099248444571744) (lf 14966972619) (lf 14966972619)) (node (lf 7449731119) (lf 96766955749396) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 1026916381478387758) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 139649654702126) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 1022420479572934678) (lf 1777753) (lf 1777753)) (node (lf 16443580601) (lf 96767358402586) (lf 16443580601) (lf 16443580601))) (node (node (lf 14832328845) (lf 1080966174076698682) (lf 14832328845) (lf 14832328845)) (node (lf 4094124085) (lf 119858981978166) (lf 4094124085) (lf 4094124085)) (node (lf 53332555800609) (lf 16845766704) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293461) (lf 96768163708966) (lf 3293461) (lf 3293461))) (node (node (lf 88859811120682653817520134) (lf 1008923973335646294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486173379) (lf 8486466156383682871372) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257865) (lf 120955675049996) (lf 15638257865) (lf 15638257865)) (node (lf 3440975) (lf 999920076709396548) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1335431) (lf 3244381) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 1080987064931844192) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 8855401038958056620110) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 6051252710184853962766) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887652990688889487364) (lf 102258474057733) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 14630469676) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101190289) (lf 1022420478901846028) (lf 15101190289) (lf 15101190289)) (node (lf 16175177961) (lf 855771900197208086) (lf 16175177961) (lf 16175177961))) (node (node (lf 963853893275631750) (lf 981883683739484212) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015777091751) (lf 8264979113515059462196) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350171) (lf 1022413883174158368) (lf 122610379350171) (lf 122610379350171)) (node (lf 14020088513050675347516) (lf 855785095008026656) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214780943) (lf 13825531982) (lf 2214780943) (lf 2214780943)) (node (lf 1144019321196298414) (lf 8855355991966666555450) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859779) (lf 15235317828) (lf 1859779) (lf 1859779)) (node (lf 3506477) (lf 882809992380973104) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1613957) (lf 3539303) (lf 1613957) (lf 1613957)) (node (lf 3154485291) (lf 1144040758250029158) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 126458467762266) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 101164599672846) (lf 1941613) (lf 1941613))) (node (node (lf 927837190414786694) (lf 123154228576300) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3691421747) (lf 1135032458745249836) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 1022418280012775438) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 8117414151631694954518) (lf 2056437) (lf 2056437))) (node (node (lf 10805780631) (lf 12214919222) (lf 10805780631) (lf 10805780631)) (node (lf 101717107974297) (lf 126455917625396) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709890977997) (lf 1022425978070679588) (lf 123709890977997) (lf 123709890977997)) (node (lf 140203773386943) (lf 999920074293477408) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11208532131) (lf 14630469637) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 8855401027962940342330) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 2056414) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522871) (lf 120958627840056) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 1135002771930857516) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14832738501) (lf 139654083887216) (lf 14832738501) (lf 14832738501)) (node (lf 16980484301) (lf 127552879132686) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879587985) (lf 918829990421299246) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286629) (lf 112161863598126) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 124807321649172) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 127553416003606) (lf 2007269) (lf 2007269))) (node (node (lf 14698111115) (lf 927843786745823290) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648939) (lf 8043618185729653817398) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202833862863) (lf 1022418282294476848) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293449) (lf 999902482375606308) (lf 3293449) (lf 3293449))) (node (node (lf 125906229436579) (lf 16107217008) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878649892996) (lf 9372080998813587701818) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243913) (lf 6936768482219049484300) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195205) (lf 127555966140476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 1008908577555300396) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 9298240000213807661152) (lf 13893165199) (lf 13893165199)) (node (lf 16175194287) (lf 12751896596) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 1080959577141149742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 9298140893534214635566) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549287205854838808) (lf 122055857823766) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16376463544) (lf 122058542628890) (lf 16376463544) (lf 16376463544))) (node (node (lf 14832378005) (lf 1144016568860000314) (lf 14832378005) (lf 14832378005)) (node (lf 68723570860085) (lf 131953610063926) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556769312) (lf 16845832248) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326231) (lf 101166210285606) (lf 3326231) (lf 3326231))) (node (node (lf 127005875314855) (lf 1135024762902249558) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 8855419052257054507084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241449) (lf 5903633721598635327502) (lf 15638241449) (lf 15638241449)) (node (lf 3408215) (lf 8560262136579375169606) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 1035953267547095140) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 9298167932724164952142) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 7231844330904412749838) (lf 1941707) (lf 1941707))) (node (node (lf 13758472331) (lf 112159246352428) (lf 13758472331) (lf 13758472331)) (node (lf 7583703085) (lf 16107044908) (lf 7583703085) (lf 7583703085)) (node (lf 16175079629) (lf 1022438071088152588) (lf 16175079629) (lf 16175079629)) (node (lf 1085498367919587504) (lf 999887088273063958) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1253401) (lf 1035926879402246196) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 9371783757939645825076) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 1022424878290599968) (lf 122610245001371) (lf 122610245001371)) (node (lf 139104127525053) (lf 855787294031314976) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 157232310435854) (lf 1008919575289135182) (lf 157232310435854) (lf 157232310435854)) (node (lf 4094107697) (lf 8855364999165921312826) (lf 4094107697) (lf 4094107697)) (node (lf 57731139018789) (lf 124809469542470) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440943) (lf 108863462883376) (lf 3440943) (lf 3440943)))) (node (node (node (lf 319495) (lf 3391851) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 1144046255673950320) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 125359358771296) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 990896381156360206) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731791) (lf 131950321729580) (lf 2214731791) (lf 2214731791)) (node (lf 3959840787) (lf 1135039055815114796) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 1022438071222370318) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 122058542596118) (lf 2056419) (lf 2056419))) (node (node (lf 12416393365) (lf 1008906381149601846) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 9298122882434240004148) (lf 12416622761) (lf 12416622761)) (node (lf 14832853197) (lf 15235055652) (lf 14832853197) (lf 14832853197)) (node (lf 1148555359906676926) (lf 14899478560) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013854883) (lf 15033171973) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 8855419042361449857082) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 6493893502061884063756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 12752224316) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646727) (lf 3252619) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307602444) (lf 927840484519739436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832738445) (lf 8486529212276024311894) (lf 14832738445) (lf 14832738445)) (node (lf 8523751535) (lf 5903651739295679725588) (lf 8523751535) (lf 8523751535))) (node (node (lf 1543675923) (lf 11678031918) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 8486430111093989425198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 1044959918052671508) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547829) (lf 855771900465643546) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805797013) (lf 12483354682) (lf 10805797013) (lf 10805797013)) (node (lf 105015911276699) (lf 112162400469046) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699579599) (lf 124807321878576) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244301) (lf 12752027684) (lf 3244301) (lf 3244301))) (node (node (lf 8412526037914533249156) (lf 16912449543) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630151012419) (lf 117661435084876) (lf 56630151012419) (lf 56630151012419)) (node (lf 108807456308923179341512744) (lf 8117414146134136815628) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162439) (lf 1044953873557291096) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904807) (lf 1144016568389681196) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439695047) (lf 9371981942711529554020) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718415) (lf 14899380244) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268876947) (lf 1144009971924451374) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 9371972905825460846638) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 16845553686) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 999920073890824218) (lf 2056315) (lf 2056315))) (node (node (lf 12684796045) (lf 13690830855) (lf 12684796045) (lf 12684796045)) (node (lf 8389107757) (lf 8486466144289054965814) (lf 8389107757) (lf 8389107757)) (node (lf 15101321433) (lf 1022435875286089788) (lf 15101321433) (lf 15101321433)) (node (lf 3522847) (lf 12752044070) (lf 3522847) (lf 3522847))) (node (node (lf 127005875364007) (lf 1026940570734198874) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 8855446073854818779212) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 7231799294908138962958) (lf 909421) (lf 909421)) (node (lf 3178841) (lf 14899789894) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p36038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204c41187c510fe0d2c3078734a3471afc36c85f30dee0bbc2d851a184720de41a5519f8cee0a328cec1250266133a8cdc34b232214428ccc4bd07760fd28cbc32d064a03b409c8116a32b03640d880710961464e16882cf21e5444e3858681222546463e387d51029463e38586790e7546362ba9063a0c6202a8afc6eb22bd462e809918981ae06c23fcc8610ff11fce41187f2a30f051c117918581b601d28c1c7d50f8d460642788328f43185c3d087c2a2ff0a54134517d87e617228bdc8750f7a45e6381872f0d5a0d1a8bbc86722eb21dc43a872ca2e7419c43351718d120a4c14450d38e0e434a83bc707029e40a41a4861520ed45be25b8508a2db1c1c0a7850ca2d7036c2598073056545a643b87bd20511d3640581a90e9a459e40d8574a2cb21ac40e47ed90ce21dc3f650d78b22435a8b1c0cd0165458631586c50a4d457e0868310a2bb0f842de50eb904243aa8adc38d1e55456643b87caa2af0dfc885c295075920fe406883f22154556387901b06d2407416782d121ed454e8608054a0371c3c3198245048e406a3dcc85f0f711eee40c87baa2a312dc267514f8e9a1e3a89cc65f227145364208616a29719cc39c47258a721c9435d8520a2930f847ff51478e021b8c39850f58e1e1b2416782d121ea14a28a2c70f0a461b241b547458e8a21a2870c705084a191c87051438d9e45063a688670e2d44fe1208634a2731c14410913921d544f60ff85caa2771f2c1d6513990161cb43a686a110ce1c5289bc877101543ae382850d0a16183487551358e061cca899c70f048e056c1b45131835215d2897c3f3202d44b63358732a2571c04324837f052a1c6c894c3ad224f21a443587cca24b15d483187ec90431c0443a88790e9a1d14433880d22491d263a48820a24b143428586050d4a1c52891c0ed02390abe32f907285570abc03582aaa24319b4839511f887610dc013511d8e061c5488dc7a3222d44661f985cf090e0a0c06780b0a22f1c0c37086650e5d17062c885c0a22b165433d83f30b9d444e1c8873aa2230e4c39d510f844e08842d8510d8b2a1664101510b8a121abc30b483d8e9a20f430b51098c2e099c41f886b0f39441e38e91058c2e219c43b883ca207127c22051018e92204a87fc6470a6243f638190fb0e2a4166433874d101621d482c50fb885219ac38186a10d4a1cb42578508a1f321ac40650f7887e43d621e8026a1e710d42188026895f12bc40650f18c7e21d43a6884721df0a7c34450eda1b221ea875c6ab0e5943a62cb8599004d439e371872c8fd3213c3f450e590d221ac42450e3a046211a870c8790e8a203443a874d10ce14c438a86a50a11437e32f872ca1bb0a7c34550db8b261b6c32985b08f47432443a474b8e961e8a3a3c7030e8d43664308830a05b40b430b50d787c217023a3c2370e8d435630b88110f43213c42047478e6a21f43a387a1052a099a869c2bb068d434609d81148e5b1c0c3964ee99e1e3aa40c98ee8a19f08f414e8266a19b12dc2148510a197202c864c87710cd431e42787a0a18b1e84427887ca187039408250c1908a1d5285fc2cd0d9603c419350bd87660fda85dc035044206dc0ef430586320d0a17dc2fb0d7a0c1285cc047044609d410050b7897a148a074c0eb01d21b2a85ac2c306c542ce1608326a163103c23a84aca15f1b2427250ad89a61b2a855c033027e01d2849c5c50826424a854c5950b8e18d2853c1b703b9429636c82fea1470de481d50a18cf6427e2178634a127011c849509d862e09d41ca509b808e089403a5099872a1a041cc50978a3e18d284ac4330c69424e102802507f14246024841300e9423e2ca908d8e161b2a845c6d9060542260af81630605421e0b9817906051e0e4328782a10708848415085828606c2841c047036e0812840c275008e088c10347df90c61f7a83fc49b00e91efe3df886b0ef541f6380907b0a1a0d2440586a70e9a219c38e507b8e021ef43e2874d0e92219c409850b0a1a1a94302871ca0f302a40ce50778d66143a83ac7090ca61b6c39150738e061b9439a5071883a01d242ac8670e9a1ef442a83470c261ad2837c6010c0e1ad41a3906d90b221843e0506b80d21412834c683090d419e43b87bca0cb41442b8506390ee206a257c74510f112a6254806d095d406680c8528a06f163c3698645206d418619883aaa0bf0b0c181505d8b2616ba82dc70d0866149a82cc7030cd610a439686ab0a11415e44083ad0fa71d2c3e95055882e1bd2829c14f069d4146811881aa09f1b54826c7090e49412e086819aa0930f2c01350478e1a12f42ac84390a41411638684bd0ab210e429450438da219241c08716a0831c0c820503b8e0640ec3a68867206a1efc3a2887920831cc439986a10bfe1c5a81ac3490d4e40d281fc879207b21ac3df503b8e061ef443a83490d5a1cc281cc2b9068d40de0e385a6a06b0d2c3038716a0671c0c405880d0e9a1d1443388790e2a17fc39650318e061cc443c8745101a1094325902f0d5e1422817c7030cda08dc397861710f240b6435883ea0570ecc20686d707a540a6382814f0695409e14a866d07521cbc812c7cb204721dc43a50218c920dfc38d501f8dca1cc280ec5270d920da280dc5272033130c2628026a02f165433e81ff0b9d405621183e108cd404e034806f0565) (ReplayFast.packedGroup 6 0x20fc0308065055247fc12588b9143e0df4324911a8497190490081c70702163c030806505521b443808031006a00dc38b8f591ec237547a8886f04960a54427817d11e221047b386650c2e1124210846311ad1e8608f89ff240a00dc41f87a11451481603180612407452c8fcc58303611e8616a89dd00c200d4032811f0b1e19048fc82a9071647fc3d051f980c200d403291f711fa0aa48fc49ff93ba1b4401b883f00c2019408f920311de0df44ff8a29055222e48ff90cd8c92446c50f49ff86fa1c040198035229647dc4b4823d05720d1c3de87c710ee1f543e5881513e228340d48e6707560b6c78449f180c6018403280670aa215542ab89ff13e2268c0a790cca407277436882d500c2019408f8641055247fc902838b240619042c780350f431e841c09207838e3d623d0c00f0016092438088c71132223445d867306e608f415c86690c6a0d1c21087a0a40b018403282a90c821b448fb91fb240748041c081c7006a3d4414a911b11e1480636888bb06fa446a8ffc5e923fb19c434f51fb80c20194154803511fa47e64638295038e3d428fbc38f1ee545ee25b850aa19308f47f3c717219245ea7eccfe70b3e3f623f8c84f0fe147d60d483aaa3e70034005851f02b947c628b815ca28345043de51ef90e61f4c1d4511b8e02446c38b51ed89aa1b2a881c46f001600442a891029f033e042dd8fea9057071c41551df838e477a8f5c2d30d9547a649291d58db247528f3c2c306da0ad44b991e58e0e08f41a34f7183d60cc47b851e39102445a8f0c2c307060c0a415c6450b1e1b4c1bd82b70662168c16f882b109e1eb28efc6d30b1e191414a823706f6168c12c882910c21e4a4b6c29512d9477615b83310615476e14a88c2a3b3431c3e1506da0da1ad28eac033006a0b048ea51d790ee1e6a8eac3390601473e8e78054a39709cc13c836aa37301548e7809ca35f19dc120838d05213dd6030806505513dce339873a9e8f452c8c784d9062e1bf27a1c035006e3d0c7ba859f1ee536be33885ca9b4b419c3e54a078b1e00d401b8f470b7e167c7c0496d846e099a450c4fb0de920fe2c9883e906320c443087ee91370b24192483f8dae17cc2d747358ace1bfe0d48f3e823f1c3c31786ff0e161c3444d896d0bd2047c01b8031107e369424684630a561cd241fc89b0c82047c0188035006e25b4386862f0d3a369424684630a562284653883e914300c401a870b194e231a41fc8a121fa22ca39aca07148225cc51888c3135a08e437086650c8a10a441f886b10f21cd26d2c5e90e1a1c2c37f870f1b5e2774321858f0e1a1c2c37f870f1b49441e427882a994f35bc6a0824f194d36be2c7898f0c823696367895d114e25f44f289d113720de411c8665084a14c48834d998cca16f23a9c85f0ea601523c1c0550f0607226c1c82910c221b2401c85f100613e2696c13900e933fe13a820294030cf403a477390c61dca472c50300e923460a18a0090af21ac42b86b48c6314bc87e411f913625b48dc91cb0d6e234437c869d0bd217ec2cd8d6f1b5e18c403a90ab023e0d040a18139067a338c6968cff0056037c063803d1b0646bc10290bb004a35041e982151b32101c3aac75500a918c66d78d6f0d8218c431280450086011c0248cff198e35541458da509d2098c26588e4a3a3474407c91d390021da64328768a39746e444d896d11a2035406c84a70946472a8e8c40709f1472e2cd8daf1a5a472c65351cf8eba1d428e5c70d07ae152c6cc8db3089215bc5f148d18d3a1bcc46880d91aee472c6b751c98a5e4722468c6f30d3a17ec46851cd8a6214bc4c248d19aee35bc4688075028a472e1d28d2ca39314c45f148d18c4a010c31880470516011436183291aee35bc67f8cc71aaa0c2413188d0a38f30ec622852d17d547161fc8486a387140c8e0c4a700e946fe186887b237b21843d951bb8da6216643088590d6946be38586310c4a1c3c8d1c399051136ee11c837121a5360e385870f072e364a6bed15d1a9346043e1475d90ca1d7253cc1451403035c03a496d913646e435f86250d6e1a7c37b91a3045e036c4b68a7900ea426c02485cb140228ca4b6c96d14f300d401b8dbb1a82167c6cc496d81b61adc37b822f0526468c03a909b0c4a1afc2e580490d9e190435b86f7065e1bfc3878a0112da0dcc1d491270e2d28066dd8d550b76369244dd1b90d7e189435b8a01235e29e42f9869f0b5e1bdc11780db006e01d484d8d490e1e36241bf83731135352631286bf0b9601243878a3312ea35241b888c49a93360c6a485bb1af946e635b85f9236f106c37a4ab781b201d253cca010e1e2adc6c4837f06e629e255bca010e1e2f3455b83711b1146be500870f0d6e468c6c491af0df235dc0a283a11a5946be2f98341235e2f341b78b48a35f0d042f991ab86fa0dcc58c51a38d6e1bd40a386f6940346ac8d18c4b1a5a28040be8db2a3571adc8d586f7235e35da8dacd11032633fa8d7c69d074a35ba500c70d235e14bc61a49ff940227fc03a4a0f941a283c03a47838f061d428d9d03d0f611d563aa80f9108a1db28d8c4f9218301548608804a35f30d461f8531093e2f923c2c85f0f0946b65148a2b00e9468e38791a3071546ae6c9870b0e1e0e6419c838aa353033c03a51a7a04a0ea28d2c14700e9204e37184b70a16)) (q (ReplayFast.packedGroup 6 0x18c02b81150db200cc01a8301065e22b449d85510ab6259c4f682bb0f6636ea49dc00d0016057449d89510aaa155c881863512ae36ec0a7907b0a62127c4be49578b2a015c008806707ea25ac4b0895707c20434678495180c60184019803112ce06c46dd814f031214ac83d493b93f625942aa82bb1b7627ac3d9c7c10dd6043443087b3061922b644c88b7057615542a888ad11661bac086814f061a46cc1a4480b9256225449e82390aaa155c2a88939125e202c49d49178e0200dc41f89771452231c4a883730c821b3c48b49018cee1c0448d89031122249c32086cf06e644444808917a28236ea405c429029e12dc8cd47339a92277408f824b0f36444c900824121921c0401b883f12361b3c320871710ce21dc43a880b1ba23d4c48b860d0e653d4e03180650d7a0b241a186f7222e17a448e491786d605240ac89170e621aac2884dd1a22e24744ffc5951e89244e2988d3a8f370b544ee837d12261e6c1c58d868f37244c2ca89dd06fa1b4416a824b006e20fc031806522261e6c1c683431ea51e6e1258913222618ac31686c70b2a27741be86d1006e20fc018811f06c60dac0b8816308c61e6c4c38a29143e191c88d491393ba0df416a824b00c6019408f8913071627fc1a18dd093ff0df433b911113fe3efa7adc2df04b228763d68795909e1e524ffc37d0da200dc41f8f451eb60df436880350c8227fc88d8f59038e22ea4ffc035240e231a489c9dd05aa092c031806512260d0c7ae806305aa01941a18037107e27fc4a083311f6527fe125911300c60b540328343048227741be8037107e047c50e8dd113fe1bdc35e836b02c605c43cd49ff8bd227fa50ec06305aa01941a18a1c9ebb0e441be86d1006e20fc7a28f539ea63d6e51490cd11713d4e4ff8a1c9e8b19dc2f485cb04ea47fa4ffc6d10c820df488d8035117627fc7b84dd1806600d47ac8e7305b63eba50ec03512a2231c4ffc331038e3d4a489c24b048227741be86d10cee00dc41f811f22220b241c6836306d6058c0b8879b145222e4324911b143e17a489e484183523c223cdc64106fa1b4401a80370f36446c7af8fd9038e17a445d479b806200d401b88c7038e3c1c6e88f5b1eba06a42248a1d093e264a125c9dd006e20fc08f824b0f3627fc2ca8841072a3642420c06300c2002c02b91d5123623347a286410d9e249c8a580b1122621040d849ff93fe237a7a3c1a91a5527fe125879b05aa27741be838b00c201941548d5b052a229a3cdc24b0b2a277408f879b13fe43247a38d49119943261b6837f207222427a3c05700ca44342ca8f472192354c0f58383123943262ca8d47207207ac48e49ff806e20fc8ea91f7123624744ff8926906700cc01a8cd51a6a0b6c6b8479b93ba092c01a8d3f0066338416d8d7506fa361c16a806300c2002c02b80651b220d5418280b11a1e33f40cc8cc48497277401b883f023e092c3cd88330e56015c00780651e8a475410083970f423dfc86488ef11a623c432086cf06e6446a864d0c906e625ac0f5892aa19319b43808f430dca07ac3978a1f10ea19048a14f458e02246c46689030c821b3c3368373219135261c19038940f19d434f48338f3600dc41f8057001e01946a482010f42015c032800f040220cc47788f1119a1904367903906da446a419c701006600d4419891d12861b6416190390dca0c041b6832f204e22ea419c66d0dc2445c43e884f1066281c81c836d1e89281e48d890103d6281a81cc033006a3dee36c905e9e8b445c43e884f10661b843368f4303d6281c7bc838312353d0e4a086cf1ee13526030806523aa352448e82a923fd35263cd91d5006e20fc48d89ff8d9e190488d837f11211e6e3cd805700ca003c7a182010f4200dc41f903900ae01940078201006a00dc4a888fd145228d41cb89770b1e19a437481eb1ef63d141b9823d0b3e434c6a485be8f37015c032800f1e8608043d0806300c227fc0d19203006600d44a888fd124e28d436c82c30cd207ac181830106da0cbc4638237052a099c1d391590f3527fe4ff92009e8f00cc01a8f47120148060198035124e3d1e36c91e09e8700dc41f91d51236249c32086cf229647dc7a1920512253d0e339914b00ae004403385e90b9617247a3847307e9244e48183730016018402b80b1119a1c0400780650406210448c81a90e2e3894434886b0f9a3c3413183ac90832474481800d0016015c00880670aa215542ab891702ba0fe44898907029e02a41f08e108497277401b883f00ae003c032824b04021e847a18840a3f740941d54f4380c60b54032834300ae019400782010da20df48fd88ef1e8623c28fdc37d0da21c047b886e50662409c7bb81eb11753dc64a089431e87190488d484180ae0194007824b04021e8401b883f00c6018408f88412406018c16a80650686015c007820112a223f45148a35056e0cc42c786690dd207ac7a1830b0ba21edc2df87d5106d210602b8065001e092c10087a100c60b541a1811f108240e44a8839711fa3dc451a5039872a3dca7b3c23d21a51c6638087189ec308f481c4841806e20fc08f884113ff452c3398f73006600c400580111ec20d541a981890c6a14544ff4f61806600c400580110322061c28b83610c6a27fe2378453088121068fd8a288f4317a46d7424b8f4227fc4ee86d1006e) (q (ReplayFast.packedGroup 6 0xf9a1f1c04107c51cc638187308b7f16442df479190d61e42413c86b104d208e43b882c8f5f21dc3d7477990ee1de23edc8450fb51e1e42287868ec321143b047e3908a20e23ecc8450fc51f5642f87d88ed7217c3b547b78faa1eda3ccc7d50f311dfe3ea877e8ffb208c3fe47eb90461faa3bec8230ef920a6427914c9033213c42647ab90c21eaa3eec86110511f263e487dc90131f2440447e78f921f9a3ebc81910751e9e40c87a68f1b20643c6478990321e22004c86500111e2e43287d68e83218c3a0475990c61e2a35ac85d0d691d5e42d86b48c2f210c30b40558eb201523a8c75700a91d3e3a880548e871d3c02a40098e8600223e3c7c70faa4806440872c901b053c1a486b30e060d2c30a86ad0c1e1cb443c886b101a1442896c70322590d1e3838346869f1c1c1a743498e0e0d221a6c70706991c5638087148e3b1c0438e471b8e021c6a286c7050a19144638285108a131c14284450b8e0a142a287c7050a1d168e2c785a28b4b163c2d245a78b1e169a7f9c0491fe5402e024900a9fb3010c7ec50d1808a43427b9c70b1ee5458e02191629b5f16546d7411f8e12047a8ccc0492331452e385914aa21f164c88750c38066430a85ec0492179448e0229122a3e719ac87350b78e1a42da85ac70f2169429e11090a6a127089c8494201808e0802101c0470405081602382048413011c10443f980920fe21fec04907f90fde02483f687eb01241fa43fb80920fea39ec70b0e791cee385873a8e731c2c39c473f8e161cfa103c047040d077601a81dc8a4b1c3429245238e1a148a1b5c70f06d514a638685288a431c3429045278e1a149a0e1c59903850efe2cb83be816b010c05a40b9808602e22e7c5950b9d045e02281168233011408c411d808a047208dc045023502de02180b68163010c05840b3808602ca050c031014104160198104822b011408a45b18b2616c22dac5930b6917362ca85cc8b9716542e545c98b2a17220edc03503b5078e01a81e283bf00d40ef41e1806a07821e8c03707a10f3e01b83ce87ab00dc1ea43d3806e0f4a1ebc03707ad0d8e387836286cb1c3c1b243678e1e0d9a1b4c70f06d1410e38090428b67164c2d945b78b2616da394c7090e511c9e38487268e471c2439147218e121c82854c04321513d0e3808f4292af00d44ab483f8c9a20fa8b0c70d22c14436023910ca05700dc81551e3835244aa6eac251049a37528e8c1a91e5547160d48f148e831d04004517d816202248b2c08b0c692afe55f829d053e295a55fcb05052a2afa8acc3f90b2e0eec365514f8d9603dc88151438c5a091c12286cb228312fc2608026a20718b4881513d825a00bc8e851038c56024487450cd9e4a3ebc1d28f94a1930ef4220801b098d43160c8818b01020282854c0cf08e23f62805c46d1fe70ee41fb4fe78d721bd27ecc08b01653e06120838d05193dc6021804705151e862ca81ff0f413d9636b85930b621bdc115899c9ebb19b40549073218a09b27a9c6d70be61bd27a2c645038e09627a1c7050e0631b2771c6750b2a17a48be49f193e23b8602484ea9d33108c2344e1f9f720e9479f4965867a25926e8d00b1eca167c7f74d7d9f023fca2d7c6d720aa16ba508c4e7141f1aec37c49ff8cda199458149fb803e10ec8e249f189d6139c1dd83f693d70ee421e89eb0ad5239628088e493db04ec09c86f893d713fc27449a38d7a267637a86f7028e0d0a4b2c33b00e925862fd833b0ded255e02e801703bd25460228047065924ee70f8e9903323b8248bcee31d3a066471049018f8e1f548f148758b2219a4374887491671b3c11e884090d34594434487583d616fa420c66d10171c047f347bda29e1ef23d9c6bb09ae1be23cdc58f104a1ea42d182df0ba21cce19786f68e5f1b3c32087178e021c5a28ac5950f41092e3cd824b0cee27743808037107e047c399880b0a2a1ecc4b4891b117208e48ea89410dca434c3e387d51102445c3978a1f0cd616542f485cb23fe268c2e4826f08da42a23d9c9dd0a2a092c399880b0e0200dc41f86410d9e1c5c43388770f66475443a880b0e021904367871710ce21dc3de8035006e446c7af88410bd23f6243ac80b0e021c5c43388770f7a00dc41f911b13fe21064058f43117636ec4b547b390ea277428a824b0e66202c3cd838b1ba23efa28ac9dd04961ccc405879b0e0200dc41f806300c200c401a806500ce047c48091d5122e452c28a8969128222e46dd87bd0f8e21dc3ea87cb102a27c450781b11081145612589dd0e66047c01b883f0f3624048ea89172296202c33b870100c6018401880350c821b3c3d9856d03621c5c433886910ee21ac3de87cd12762104019803111320aec8698349035208d40a4814f1a5622cc31a8515031124ee0188035112a21060d48841075a093c6e7480b86fe0dcc44c47b393ba163c1258733023e00dc41f879b1202475448b8f73229619dc380880b0f6618b41388f450d3e174449d85510aba156c4b388b7142226744f68dbb0dd2199c6be493b801a002c0ae8951127622da4a8c0330062160c456c57b03111ece4ee824b0e66047c01b883f0f3624048ea89172296018c33b8061006600c43d986c70c6a47cc45685510a2a06c40c448ad8e02475440588ad23e6440c49dc95113f522b688188b68f671c048ea880b001a) (ReplayFast.packedGroup 6 0x4d4689a87310bfe4d3e3508714a69b0434186534b8352412a9a4c37325694d1e1c7873aa68b18a41b5533d98ae4cf496e910110e220548c18c55175a3d861b98f60a6870dcc9a0c23d20514cfe1ca873aa5df0dcc977533da5ce4c1462a533b85921b2a990c6d926414cc640a9101230621fc99853398cf60fcc2e45337838e1b4c2d152fb8c2a0d3a970d2fb0aa64aec295850b0a12053c21292e0a5f714ac97d533598ae4b748755333829e4cc689a87310c1e1ab41a7532f86ee217a996c66d22694cae16090a4a6530fcc80b8b04a64f1b7439148638d02218a992c6d50df14c8e11e8876a6430ce437c531f8c0e1c7298ec2c106720bf298dc0c301394bee96e92faa633071c16f52bda5f64af428552e7871e0b24973873aa62f1a041c8873ea6130e0c1619291261d4c1662b852b16ee4c242bc85550aae151495d8bdb0a12203c88091bd10e24b4438a86cd260a1a84353830d021a30b2968c64725a14c561c190b4a62720ec558531190762a7a987c38325954c269848b76a0c30df483047ed8fda3a62986d21f0e320df4594530b87b213a2984c52b188606a454f883b06fe44ac43888730e921f4c2b983ab09de0cbc19891130df21b645625307885219bc2355305865e1be2981c17106d531d68898c7515f14c0619792ff8db21be263ac1e503d6173c63a52fd90762a9a97dc50d0852304297cc3590d954b5615d92d4a5ef447c31a52f58e96185a979c71525e31e8c39852ef85764ad2976d14306d14bae36f905ca4f71b5c93d52e98c221422967c6d10c924b3a973c62925cb0dac0b88362a5c701fc01352e18a8a2e5a966c665259a21ec83952df8da22ce296ec14f17594b6e083819909d20f6423552d98cd641ca95fc2bb257d48d63239234a5af04d408a52d5902a44048c1887f10ee183c83952d383d6099a968c649150d4b3e1c0871ca59b16443748858a5970b0c1b252c990421cc2837c66f20dd2f6e214842517b54b1e0a7834f0c2a45b2962c6d10e314b0e054866f04d14b0615d915e9d3302a43378e98a57f0adc58d52bd8abe4aee25b8c2ca2a304343759150a57310a4054866f08d14ade15d8348a56b41ec1a452b38276046a958c225040d4abe0ac8398a55b185428852ab852a0ea2954c2c305fd4a9e09b8114a54b05648aa52a382b24a62950c37104720d2a94fc6830c694a7639890510ae54a6e1aa8398a53310cc29f8526a52f0b0c36552958e324a4e4348572a5230da4120839ca51f21e43a28714a51b19043678714a517022405c5289828601d2906c43324194a1e3659285876e0f3a941c6790e714a063718730a2ef19241bf8716a06740cc28486050c1a45dc38a527fa20221fc398527da0461424306872ca4f7179c887526fa202142a887c5c90b9a186433e910f24de080293cc7a30e2d49de4339023226949d633e85c8a4e706ec0ed5271819e0a32937c1b70b6149b61d983f48ae314cc90f857110e149ae0c984cea4d31c5c8b98348a4cb17bc93286f4a4cf150c91652658cf2104420f85c8a4c7064c76152618a8e1c8292fc227040149764388714a4b743e428452598dea495e36c8342a4ab0f0c3e48054a4a7194c36d8720a4a30e1c1cc524f9e6a3cc42658ea08b5f17d42d743cd8caa0f3482e4757a2021d5a918c6532461493604380b09c9302a4724524b81da492609c8114a48f1b549095245846617f2921c38306d120be11783428ffb10a425b882f106a43e43f987fd0a2211ac0cc84d0a48309041b1523fa46a143291ec7c7101948ee15c8348a47317f437a5237810e02e270fce1f1f4d48d6865871ca467043c3b98742a4631b6c82e522f8a8e4132916c6570e4148ae04380b2a453187c39048438a5a109442152278d021ce2912c52d241d488e28286f8a4431504390521f8a66487632387148a7b195c29e8720a41310e4904521b8c8e14c490890cb0e29486606780b6a42f195c39152158a92195c39345718e9215c2909c6570a921c82908c4b70a62483e2128508a41b14dc290520b8cfe155c39c52098a761482903cf0303263b52902c1a90ae5480e11481e2a3ef1b5437b51cb846217f28e1c4290a1146e60118114a34303b408a519b89d613942608114a32f153425e8520a2fb190438e517b847a0d3a8b7c22903b5457633f8738a29b1fbc88cc7f90999444606680b6a0df08dc4144f839f0616ec7fc50538e821d0a4f5c39d1fc91e6e369879a886f10dc4f550358cf64462813c02923714086383919aa03f010c8be49fb802627ea80ec4a5238540664a8919690271c1c40950158e1a4062301c60320dd3d8638090349b331c0c81345af8b2616ba67fc6e722b91c9638687248e8f19b43a348d18e1e407243bc70720a521ae333901490cb1c2c8fb48638e164442430c70f2395217e3838f6090bb16446cc485b808e33fa427c22f11a12136381917a908b1c1c8d048438e0a45ba41dc70120410c1609c830490731c0c80f482d81a60aca1a5c707069516862c785a08b7b16442de41cf805a073a0e5c02d0395073601681cc839300b40e443c5805e0f121e1c02f07850f1e01783c6813700a404d40978052025a04cc02901310276014809c821f00f408740fb805603ea055c03b015507be01f81ee83db00fc0f640fd805603f20e8c02d03a103e601580f887cb01041f243e78082)))) (q (q (ReplayFast.packedGroup 6 0x117c25953af81aa12c29d6c07300de14129d5d39109654c160379304a75305140d853a788260fea3e4c7c90ee14e96039806b09610f162e983c4a7471a1415553a1880a1d4a9cfc07305614e768309127273718ec368837d0e2d4e661608324a72f19f40ff85caa72b20643e753938dba1ca29c8c45508c218d29adc0c926b54e3e07986caa71b037c07c47a58ed61e929c5c5850a09000e07d8003012d4e2632a93878dae16c29c2c4c90a094e0e18a86ca8f131e243b153818b5a0f4a9bfc0e101f14df623984e307e94dee3b480f88edf1e243b753798eba02629bbc07f019202ca8bcd02320ce45e29bac7cd0f9640f48119178a6e71b1c19453718e0e4db49b7c8290f8621f48bc536d8d521ac49b5c72d26d340fc1a353678452077a9b2c22b03b94d8e15b936186620b7a9afc52f25914d7606b9084a6b701fc0505359988214bc61b5357897a139a9aac4b718754d2653b837f178d29561b98a54a6770dfc53947ed8fda0ea22d0cd830b414c4e35683469cd300ac017802d1cd14c3618b828307394b7e6cd8d510b7636aa968c3190235178e3a887d70bc52176370911721da21728e8c23d04d1449603f80b0980b06cc0e44a5586e22aa23dfc37f06e60df452d47b9847a41e43df834a861f1ee429d8c430f7214fc2a085130a2e0c3c52a8c0518aa14ac96f930d10ce408c41c912517aa2dda602c38323a129563dc8541061e14fc28b852b0ab229546028c250cd63a660d48f072269301629592df180a2f545bb86e525a24bca602ce9910f21d149864a5585860e0c1b482411d3221f443c87f10e8a301441d8a54861f0c3c62b53018ba21bf27aec1eb1eb94bf6324871aa3a31c3c16186d906d218b43654a878e1e4cea52aca91150e2952892d32d224944ae1649300a24b451c5784e99a65a44b45704e1d840a0a2a602cc05184931d609b811a98cf032c05b477581f61da43ba4c1d8cf618d25ffc66d0e590c3e18785410f712f460cc8e1c931b1b741c282c30e4618841b447b98f7230e23f6c7910f990c3e3dc830f0aa230e2187cc670a7e156c2ae851718aa4b9c5bb852b061e26340be91d118850c3e39b83910fda04343758e99183a2ffc57c8423015219bc892819f262621bc43690c70fe246f423583d918ea2f4418751258ef61d149894e99835230445f4912515d51fb660b8bf125fa1fb45784c6b86d60b4408e4c05980a3a645824c678f7231ac63381a90a562aac895911315e94cd619783aaa5c3090498a5125a24a3a6296ec2c9071e4d149a3498d86ce18a439d47b98a561ee44c68549266a4b749705335931a4b744c69334a6871d843b65335902a460c5d692a1153d4c7e15c836f06914c1603482b0931b1ee42a3898ca6030e34562c24106d5263656287b90e12141c29585650a920e1c9808c5718864b840a486d5260a2ddc16483690c5a1b2c25a8509084a26344c592eca60b06a441c8f079e0e21fa970d2e10a194c06880887f18ae20e489a8b770cda2f545754afda2a62bf2562c7b90a8e2b12731c10d0dd64cf2562d2e70f7214ac56285491cc6157c95d850925c310945f44e63a2262bac6218be918222f6e74c81a922492bf640284f6958b1ee457e81490a920e1c40787f9237a2ddc562855f257630b408686eb099e13bc36a86f90e460cbc310830d056a0da2562c38720ea203c3d5881116ee1c145ed9113158a3212543ce99150d2b16310863706d20ad41618ac518221fc474c8c01150e163c8374afd96ee2bf42af88150efe30b40868dcb033531be36a86f495fb1ee42a48bdb070e2044382907522262bf40d48c1d15f22ffc637858f0c8641bc5584afd902a1dfc0ce911315fa2baa642c6d50e452bf60548c10958b2bf452a8ac50da60cc41bd931897ab0b241c693028f731ee462a4bd1874a09aa3dcc7b90a56321497088152202460c4388bd126a62f5473186a7257f053c9a44e6386e64c7c8144bd18f723214970910110e220548c1880f0ff246f42bc852b0aaa155c5e88b7710c61514731864725ba1c5435393491759398e5cb934315b52f469778bb7173e12dc08686eb09a20f641f08bd10cf2173c0f2915f061e4c0495f4c858f7214ac642854518ae4d4c88092d121fa398c9088c110aa630b295ec6470e35398e2a28be8990b1cac973930494cb03b408b47b998aa321429587b9266a1ee4642852b25ba4af23dccc8526aa1ee428385670aca398c0a4852b14ca06a463c8ab11076219c8118731226a4c46355860d0a11299616493110a0e29942a553119e5605f41b24a65885e14ac1c6847926ae0b249888a64a6af2be48958ab094cb1c3c6958a6506a6117431a4a6594ca3c92988c2c90a5605f40bb8a6526524b7c38c930f90e23c1e3a4857494cb1c3c1be837f117e299446086d925d9398e29590eb18ad1ee69aa838f26ae141c164814906d609141208365030a060c0be930f05560db40a687b91b9706a462147b99b963c3c73180c505920c1c2a59311088621cc04c87d30ebe0eac3dc832f0256086c19a832505b63c1c11081daa6af321429592bca6ab2ddc982883910f21d14988533d86620adc186532b846e4b0a981c24126064902977c14f25dd321629585072202321499e532986724caa988c52b2621321643f872b0aca159c9a99117107244d46428b770cda4ca29a9c87f10e2) (ReplayFast.packedGroup 6 0x1dde087877707cd539627b937b1001538e2e28204a9c310641e945ab8db216aaa6fc3b3081a0f3aa6ec4170a09536e03c8098a9b3157ca5a54d7846601d2a6ac2250685534e2f9864d0d3d53469e18116a99f0c7c36554cd81ca045aa65c3130d9542461169090a74301049d054c98db20b0c85654c7801a005403a54c58016004c03a42f585ea0b9c36554c3a7861e3292ac41b01b212aa17bc04107624952174c10505d20bdc36554c1892e23929bfc67b0b950216094937e8107020c0428634a97f136ca5c54bd883604ec26d8504a70310649c054538442514aa5dc32321711d56015875487cb0ec42dd83e4a97304ec53254b788e211f431a54b58cfe1cfaa59c36f10bd45e611c9178a963157c8ae51c98dca0cc48d3872ca38f47248e38c330a662f828e4d1c9238d09f6139827d0c6952be07087c88f13035422a80850141026e04d8789180952b607082db01f5097e034807109621944255425784ae181c12f45ab8b5642ea3c6c13b09b6045a0f7c78d03dd52ae07091d3825a03e48e984f281e3137c0788116a95303b486854a789060fd2835c06d20d55296101801d0161528e10681b303995286119822b0b61527e241922aa93b12c4255865108c541c606d9070a93709dc101801d01695266017840722a5336e66785bb19b5355e6ab8d5b074a35c26abc3a10746355aa45c33928c5334ea458d331ae20b746695497999604b4691549585b204ac07d549385ba3012a48c13102523372892c0c92249523e0618079012d4d9e2c9859926cd523616e8b34a917522c66a82d71999522e16c82db1a691e0e0d9878280071d4c3a7875f0ed2000aa44c76901f93366015802f19b1521e1799462a90b01fc05a5471882251c2a41c69d2489520666d84cb199151fe070913ca8c7164c2cc94629a3f167c68f4cf1808200f4678547d8d8a16542cb84e909ce11cc1fb547b8c2a143aa3cc5930b3208b40ef547788f64ddaa3ac4b70a1551ce2c9859707a51f5e2c98595248a472c6cf47518fae1d42a38c5950b2e13641fc546f865e0ea2a36c30919cd51ae20a80d508b612caa34c879207a0d229d8c0d52761519e06a84aaa8cb080c19451b78d7210748db54638456077a6d4c6d30b3e0b7a6cfcd2b1aea0e946b64cf99b3e36a42658cf8a8c308cc1a1545f8b261654038806f0bf9517640a91830691516e20e869d28ab036c25854518db61ca29e2c15702a6009a860cdbb212736941d64321807a0c84703490fa18213ca3ecc6190c420a32270c4f70fb22012190c3210db2430c6fa803f1c56138418d8e37064200fc715890f05b638a436b90ba998b1b6486149cb87660f4a270c0411c9613842718e548b8f1f6c40244e1864200fc71580411c96424c72b85c700e201cc08c802109c208122e3c0411c9600fc71590931cae047419080411c96008c01083f909c30104725803f1c56171c36c902b0dae51447228e290b3e272a190c03f1c5601047258cc7198a138409d84dd08224f14022832106361bdc2e2915889c351547128137198e331427090bfa7860452270d4551c4a04dc01f8e2b0082392c6638cc506460c8418d90bf09c2045aa2ac03f1c5651541918e42a8ab01047258cc528aa331c9e1811d09c313843655455807e38aca2d80411c960c840df94550409516e11182251c660e9471b54598ed203eaa2bc225040951562e286f4a18704d48615453836e076aa28c1df217608b42e54363859e09141b1525f8b9e497c2e4544f8b6e08b482e4de19bc23d5c1278f92a2ab056429f9154a89b032c926544b8d361a5431a4537886614dc29250f58d9243d2a24c633048a091c80a5447896e1442a22c38f0e7d510e0868ecca88310cc290543f8456078aa1ec02103bd50ee28a91ff04465052a1cc64f264f0e149935235a42214c491a5437a4f21cb2a1ac52f206533fe2c88cfea86704dc08b54318d92144c28e901b06d550be38a90cb238550b68bb90e521dd14f636a853ca85704e408d50f58a5210fc87a5429897a1392a13c3f309c950963a28716a84714748aa50a18b2a4282a10c14f1d1d507e1f08ec8a83b153485b541b8ba61974877541984520aa275ac10d1d69505e2a6920ca82b036c15454138e5a183c1a35411853e0962a07c2c906c543be31f90eea81b111c12d505587ae106482a540b8aa21ce2a04c22d03c5501e20c83d6a80b197c9b854038bce1beaa00c3e127ff47cc43e87f108cd4ff60868e8ea7f71a9c35086a50d9a46f43fc830d099e4fe619784ef0df14fde6d283a8a7eb1c2c9f9c2c10d954fc614f83a8a7df08e41a353ed836e08029f5c10d1d41209e4138848a7d305149f3c0d903614f96163810105fd4f8e32a846320ba03542fb85f500e94f860838326a7bf0ce485953dd8da20ddc38b53db8b76403a9ecc1410a094f5e0ac93d5897a4a629e9d3c90276045c86884d7063e4f1a9e8ca99152e14bc55053cf8bf6092c03a53cd895212cc0678486a79712c42f483faa79303bc07893c78dda1b2a0e4c2db03914f1608c93c381e203bc36553c18b9e17f29dfc2cf048a0da23e4c401076203e43e483c2a13f0f4c1e78655213d4ef62d4845907a14eee20e84b327731a5c3488634a76f0bcc08253b58dbe16da3bbc7e70eed4ece13882aaa4b3107420d807300e24962804c0db09653e0e7c19008a763)) (q (ReplayFast.packedGroup 6 0x56d40ae473f8d020e4c39f45378aa214da2d8d3b52bf216c2afdc49b07a557e620c83cea6f34de43a755f780460572afac1fb1b5d42563289094abe701bc03482a8abe3034c05055efa1f21e72af6c64b105157ae11782a89c770e8c71d55e981da540271dceb9032e38ea824c6610d153aa671681971d513eae36f9048958b0e445624f179f563e241d18f16abcf540408a810305fd209e41390eeabcb105c1e955e38cc61a22af0c5e70b95577e0c880d321893c8671c8f21032e3ada824c65520ba41242d8551183ae009a948c38d2a210ed61da83ce86cb4a441b255dd83263c42aedc53b2839576636b85e724f6570e2d885b5081a0ecc32a83ce960f2c1cae18ac0abaf0644aeac1410209574e02483f1004d574686a850eab9f08a4ad955cd8c72174ca0d8827266d208e4118846ab970a2414386832455572609d8116960f0a7c14a8b06ab8f01c48dc55c581b60aca1dec3bd098d45168a286330a49570e14e8a58ab830a248b18290a15f42bcadfd0d109d956f6ad880730832076c2d855bba81e18a439f55b98c7e096aadbc66707c21ff42e055b5803e131aad9c0cd05655126a2490f506d541260eb9048ab6316dca2781daab5f46042e0415b859244ac25e815b098640640fc8026a4b7439c25b925b10f156b6877883d108d1ed61858267218e1ed2ad5cf5f04a63792ad4c5d10d11569e12090b4ab4b48dc05c808906d1568e7928ef32b43065471e559f8cde0a5411b92f4ab3b0aec0a784b720da4adaacdc555244d434e372902320ce1cb430790d2ab3308fc0fc81c28b47190436785a2a1ef1b2416390f70a51565e29d9594aa47198ca915595ab224f142918525098a564e21f8026ab23130c21e8520ab1f00941dd9564ab1b16544e990e8a0ff128483f558b8202062a97ac42925ea4b0aac4c36f0c7256043de93eeab0f197c1bd829f239156161bd8295046e3d12aabd3470c52555aac1c373047a1cbc8b990d2ab03071c11c9410a2e319f49cb81ff0ba245c2abfc3730e2e219c83386e521a6183ca1b555390ce183caa9557d829e44d4398860f0c1a1aac810557ba02e4e5cabcc41307e955de38b87a38f4620e2abac53b254955ce82187a32659505e25e9416aae319b414e9057226948fe2128531247d55be321864515011c96393861f0e4955b61c08237052e410c7a2956b8f3221caab4c58b0df9470625291c0a65f4f748b9932ea7df0ae41ba93eea75703549d553cf8bf24f3a9f1c6d727c54bb638792ec886f0ef421b50358b2a40d2aadc62f2ab54a3e31d928ea4f318ec93c509f881a427aa72c12d29c90bde20082f68137083404d42e9827e0ba29e5c40f27954b3638192cca2871c3c8a15159809245623e3c6e50f8d171e20185c6aa4f18eca9355238c76548a8bcc37122f1532638794c8a80319aca0054238a26508a9b6c60926d9559e15d93eeaacb19e492f5537882a54da55bc045156d52b609594ac87cb10241f25493841a524aa4dc0cd2935558e09480f88393085c0e450b981a642e2ab0c47b2431077e11681de8b5310742d453bd883a4ef223ac41308e954b61c4952caa370e14a8d54cd826a5332a5ec57f2979538e11394e2a4ab162c92a4c05841a30129dbc13f276d4e6619c939899ff199c67f537d881e4df2aafc22903b94b4609c92d090b7088c42d5485845e20b29f6c22127d90c8601d8320939710344e540c981925212aaec41728e549b6206926ca017103c805411f8c3a047a85ec40d2179429e01a90a68f8f1f1c869555ba71e023c0ae555986fa0a748f7939aaaaf0e3ca07528fa51e41caa99c2c72a6543ce879919302a20da293cd27920e555568c188730e31554e8338346aaa310cc29f8524aa9f537c2e4554d9532191461f8649188a192c5f1954b8a92494a235c5ff0c0e4daa136c26d0c2a11aa8d2c22f234953de1e8801f014142e611482b28b8f049c1d884cb078e171c27b44f5862e42e2278c3cf29ee0f4a028c4f100a213d2aa4c38d0551551e207847307f55516071810eaa8700f40938752a5d7076c97581dcaa83033c23d922aaa7f13ec27541df8b5a077aa9ec0cd249954ee3148633090d54e622184aaaa6f00dc06a845b00ea00641e845a988b216a41eb54fd81aa53f2838c23120e154d6047808d0c69170e06c84b288eb170c23a83f6aa670b14013553188f6033c255552f8cea10bc8d9c6510c692ade09b8ab686230aec18891b3068d4a5e3879296aa5b15249c9552b82aa0544874552984fa033480f5527853e45dca92d0e50d15548e14e8688a4cf1b54933552189d61ecc272551f8b2e165436284e5051f103c1fb4287851e18a414342698cc609a2a8ec5e7272d2e1e5b58557170d51463299450aa3742d436e86210e5154664409134aa2f412c3bf888120e554560548e2caa27463c2fe550d826e543408b84c50a4154461649240a0a341442bb550f819648aaa86c13701e22994293550b897a156c29055099072412c3be887eaa0f1af4193538d82424e32a82c0f10d95540e2718116aa0304e418c8114a13f49b41d9909ea9ff167c61554fd88b602829c7c0f5271d53e603b94f8a9f701bc03581b0a9f302f404c54f78caa16c2a7ac41100e953ce37880e8a9e3103c23b83f4a9cf033ca7354ef8d0a12a2a76c47b29d7033c05954e988860f3aa73c4770165) (q (ReplayFast.packedGroup 6 0x5d163299664ae875a2c31385412a155d063de8346ae7f01a4255573d8c3e1ca2b9dc06909595ce632e8686ae6f0f042e89230ae6b15548a55733a07a4792b98c63d20915cbe275840f13e15cb61b782deae570ecc1e852fba07a43e497d57298d5e4892b93c63d0d155c9632f8686aafb14bc2998a82a5ef19d497b52fba5f61442826c62708c51b7636e904ca6db4db4b6f52d5a5aa1432392c5390e492036406903f2af95c8e1f984eca453148c29286bb24515c7e336971ead5b0aecb5657218c3e189c34f571f8cd62b8ab8ec2f3032117ae07395d487d717ac33883eb0b91046609a8118ae371934a88c6df2a215c662359436a2e708f48b957118b2a585a1a7c2bb069d58961619624a8f70054b88450f85761c140a7970b0a1e51ea8b9c34722e61c72b62c6712d895c5e313828aa4f3197c93c57158f560b7ab41c48d2d055c4e31d8714ae23016c08250d58b2219a486a570f845e42aa1f6c3ed077d443e82e94df221d5c3611c87c6ade74f0c08e55afab5e1fea7aec2371eb95b1632696f2a51f197c947547ba8f60d3aaf6c3872d89509e383823920db108caf6461587e6509ca5484ec8c231854308906d10ed5c2e15d814f2c0121364269709895e439ab83c65f21cd4ba6382872d10f64ba443c5705a14e0ca2b81c2b905c54dae336823d26d55c0625e8a86a7270e249c956ff90b2203c28456fd8c660a32b7dd06710495be636e83890e455bde40896f58fe24ae2b79c5e50d3d5bc633b870d0ca25a12b1bc4292c6d5a4eb49873aaddf19fc2b15119a23221eab76d04702ca4112b75c53f28815ba6326905cadcf1b24b09843d0a51564eac895930a415b963a29042adc7055c21f8528adc307e4ae056df8cd61cb22e0c6650b8121061bc82390c922102b6ec4332a1555561bb9554adb7062c0c8808102b9526e111949aadb3032c05956d78ab61cfab09c2cb2c255b56a8596d38c4e5a2ab68c0cf24995a5eb4b968b06aa189cb6156cf8ab6452ab66d1790f1d5b2e3278720ad73192cb5c5511acca5442b64c2eb0d95592681e964920595b1e29081710a514b4e11b829525a55b162a0904d0d761af4b5f56c3897a156c29456c1a0461e3ab5fc1590a820da43198526ad7b056482256bb806a00cc18156b98cd6108c9b852ab8fa64aaab5bc55d29695ad61f9867b24bd3aa67548f0ead6721c490e532b852a4caaaa7c6712a9d44262c8866903d64422b58c5e52671553e2f2954f20b95a760a793310a152be6b3e8ab1052a2be29a4d69d26915abe161815906c94ba642c90f925d1184e3818612ad5b11acabf56ab8c7e4372b0ed27f1099504e8b0961d0a4d3bf60ac912a9d973cd476581931df91fb61bd9585052a1fb29b6c4af23851ad63e0936c8c27184c35a885923064db643d94128c27184c9b65555aaaa217a531ca6316860dec5594a6386fa0dfc53156a98cee44fab53c64906fe50da20cc41928e55a9620984eaad471aec27656a19e763edc1d28fa4ad3f088c154569d86e65a6e1b88ab2ad331c2c340913eaaf71cfc2ae957aad2f156c39e539f80da4e7ab4ac55d22b95a4632b9690ad2719fc2b1873ca2ab0e0c8aa56918a925a3e1c38726ad1b056480d568b8ab61ce2b44c0a91c795a1e1ad8634ad0b10cc29f929922c2587626184c52c3a18d2b41c067006e00c4030949cabdf57bc961524185860e0c9204e3f9c7e3af40cb8f26ad0310a4810567f882a0f5ab3ec29f053a29423d7c7af0f9559eeae9925eacf306a41d65677a71e54d40ae5675870e4a42920c391248159ce2959204866f0b04081833705fd59c633c85c8abc70a74af1566f882e0f5a40fc819103d59b6424884710a640f48eb966b8fa65842b34c6db0ca616dab33c29d0cc61a2ab32c037006a16da1d7c1a9075d5446a8885b0acc701640135661827e0412b2fc1590482490ab2ec64922ee0a5411b825b10dd596e83393eeacb3164433384291051595e08984c101ed57ee4369176a0a719dc1ce43df87be414a42ad5fb08c5180e1b9870105761bac30188550e2d595687b96538c561b2ab28c40b121d593e36c82c32286490a87bc2c521ed593633d85c8ac9754cc36556498c261ac41a347638872149219ac3350ec602623adc7410eb5591e27d9356ac8b1b6419c86faac8700c40198188a4870b0c9215641846e50429a6c6eb26991eee1ce93148ec71eec3b1563f880e243ab1ec37f14fd58ee8b99176ac73066472756378cde20a2b1ac1c504b158ce2e89396ac63011c02485ceac230a74331961b2c224742555caab052a2bd2b17c6df252d58b60db8328ac5706dc1015629870655d29f8d177224e4fc2b13c6550b654d16164838f268a51129f8c37f27e1589636f92ecab770e3cadd5623847240a2accc2cb2b31588621c854f0a49587e8c8931ea3d7008c01291eaac3b090c11f8026a63b1b6498e561b847a0d2ab0cc5910cce20a2b0bc4bd0d9558562a69428a0ef44dc8339076879700941e595b0ac270b340135611832a0eb2b07c6610d0d583634184390c69582e0ff8328aa5b195ca96425b8f2a096a9fbc37127ee4fbab04c225050d581e9ad81888a1f1f04287861110b1581633c85caac07039c08256018e0e203c40a88592306184c1a755ff882e0f3a810c14f20411ff61f087fd19fd57f614f83acabf308fc0fd81c2ab6b) (ReplayFast.packedGroup 6 0x60fe2cc8597307d1f5e3eb83390b261654c0b52618c361ae4930584f85720ddc16f584d8c361ae40bc817b0e51612e0e38d3c8faf1ae4c1c945f3082611c37c841f309606c43eb4ca59a7e35b41278ca4b0971ae4c24c6f91b3e16046da58478b261654c22c06d00d617f2c21c65d28595ed62ca85972f6961062ca8593307208c48e5806d056560fe9e29160b07b0e1c5d54d579aae346c68c839f1a2d60ee2c985992abd5d0611c82b9074a5d047a258398d721bdac1bc6b90df160d62c985992f99596e15c86d30472071c7a28a1d05bd1ea6b2d87a8b067107c2fe58319ae6357c1d28d1cb05f16542cb846501520f841fe8cbab05b106c258582b871e6092c14c4fb18dd609e31086290d3d60962aa873cb04719dc7c0582181ae57aa8d4c41b2351170688b90ed0b81607e7848dcf049e3c52c0ec83b1545606e3978c34b0330a747cd5817967a314c5518c572b9a3132c0ac6f12159604e14a829f11e960461b9871ab01f584c365486b90d620c467f580d8bf217ec03a580b8d7626aac04ce511da2065c79d5441897a5102c03c4bd13555f8e21c97e2a43b43e43a292250d4a4872c02c05f00b61412c01c3e11755600633c9630a45b1b549165395853a4e54b3357ff8bd21722bcfc6492f3d424601a909097ff08dc324866d0e0614c4212883b10de219c41490230d522ffa8bfc23722fd477637291dc9357011402484ec935326ac4d48026affb0b2c36555c38dae179cae157fb82b25fe629d9620ae23012425e870d0d965c442cb90e900ce0fdabfbc27d203d5fd62658ed4a1630e8c7df446d881e42c4256846d0c694b5e07292d6a9eb0124a7a57b786625eda30ac4bd0c295fce09c8a64afe321e481e93eeafdf52cc3de9584abdf06a4830426b86de2032132c26b0c1e099283cd079085208f40a796810a220e8caf74f678cd23d9abf6c6a910515fae1bc82392fd319b4405521d8a624872bf3c5512b2d5f960ca8e40afc719fc24357e1881e0fe2b61c6a70e2d435e37390d6ac971b64386862b087e592ab29c70d2ca614a2b2ac6d90e1a12f42ad96552d855f7e28e8738afbb5334b8257db87121b72becc09f08c55f5e2c78641220a1cbabeac86f2fa7441c99b557f8d9e55fa9b4c23906f2202e40597d30d4e4da2be9c72d0d42202abe8c63b0e2d476632796f89ecf3d9c0f591d904cd5f3e36c93ed0402089417e57cd845a0772be5c2cf048a0daabe4c64f0e4545d63369157224e1f2c3509174af8f10c4bc657c59d76065c71e5109846e0a5488450d78cce435abe1c4b50a2140ce25b86e320655f06214850caf7f1eac9b157bd8102009abddd27f0a19585e3869616ae3308e41b88346aaa711acb8c95530e2d5ee636c803500660c0282fc6d927ca04049b2905eab8719e4ae19670a72b4e541d655c3ab86172a136c66f015209b2759ce371d66065c78e4783807e1e0a8bdc70722f55e760a7979ca61f06a43208533261d45ee0a784292c6e1f0c408917aaf6f0dc46dd8da523e941e60a7842920f21dec87c903d22f71444359917aa24f45dc8939156a2d345a443357b588260fda837c58f20dd5ece34f80db09555ec67ce859f1ea15ebe29d9196ad3f033413b969eaf5b0dcca1b57ab84ba031412c45a3842e168a14dc29b22a549f689b927ca0df191483757a982924c22bd3c65f21e15e9632f866d15d55e8e579939717015e868119312af3f08dc8165313a26a1cc43079312ac6f08f4b1b579d8a161acc95f5601ac02144219ac87d265906ae06181ab06691dd606f81210ee94dbe381866b08464dbaadfc6bb2b7e1392ad7c10703ca56bc26847fd8dce1ff2bcdd0e524394e7e9cf80db09595e662e99738af2f0aac1bf8f94af2b19dc84a579386e6203294ac1a906e64a52b0dc1492c355e4634c8634af1f19cca0557538d761544ba9940aaf1b1944b5452098a9e4822af9d5f323114f869f0819aaf170dc4406578990de2064a915787896e053c28847518dae19cc2d745e18ea21782bc2c6d524c14a760d4929caf0714fc8235731853a5cc2bc0c4390aba148290fc745243d461e40e881b21f2408c91286ab0e6116be32685f329a63d4c2d791870ded4c3e367930f0e295dfe06b82b2a4bb4d0c9c650e5a1ca599a875c82121d64d7c89a91010d4217fc92e577d8036045a3fac08702b91ede3db87f4aef71b3c8bb54d7883a535abbcce55032e3b52910c64f0daa4882bbbc29f2e615dd62e89336838307041695773847e5832bb8c29d07595dbe32f9134aedb1074922576b89f64574b97576986625562137c223037a09bc1004783841a1e0abb3c6d50e415d9637884d70d951d5e3828843096e1d5ab46c8d10a825a32b8ad2cf0702071cb8a886ca53f090494f56b3a2025aca8e1c4b723855d8e40c87c2aec3037c3aa563bac7636eabafc4251051180e25b8602ae7b436ca2985caad7f0e1cb5f56a98e1e5aa2abdd6d72af50f2e32a83caac1b1c34b0650958e1a4252b41c49f2d0558be2c9962e8b831b842e056478a9a591a99bc645266d23462a0838702b20da435e973d11a15d76328869eaeb704a43aa57598c4e502ababc61928155d562aa8738aea714ec3138520aea3106c255574f8aaa5d3639c90990e795cee038973aab874fb4ae1574987125d22ba5c54724a55d262a386dcae8f5a2c313853b2a15))))) (q (q (q (ReplayFast.packedGroup 6 0x18b4a958ad507320a424bcc2fd05fe420c96b8d4c91ff1f5c2ca859904c2082447f83971a9607ac4bc8a011af20dc455e4a018b2a16643eb8261041223fc1cb8d4b03d60a646b98331169a28041c48c86940316543eb859904c2082447f83971a96164c0f58c7f2b0625e247fccb911fe60ec50081eb0b2a164c63f86c70c5a0da414c8383169a2af451ac331038e34ca500c6c70c5a23fc1b4836d19720a4c2ca85990fae098410482990b2635141988387070629a45a68b4b16a608dc334826714021e7247fc5950b321f5c13082091a1a09843eb859511fe07ac51a952a9973098414c87d71aa235a41ce98311abe51341318cb89ad31f5c130862d0d8e0e741b54d518b2a16643eb8261041234326a6ccef0612351a4bccbab03d62b5214cc29912f21ae4aae86f49a8701c4039834299b7336c66f4d3d9a4234542dd8d2892a7254c6dc4d0d873a352a675c2ef28c533962ca859928ad0fe62ca859707f215641fb4cd99b2a167c69b49798532186c4bc86230d3e60ec06d822f0fae49642c98fe7028e2ae48d64a37a2c2471a4a9cd530b76368a47fc953146e07ac47f49798b32164c9b28978999f08bcae24ab99b72365c2cf8d3e92f325e455c82990b2636e46cb8d3f0b3e3f9c63981471e8d2ae64bc85950fae1664117820505321b1c35f85930d723f9c28084fb22b236e46cb8d3f1aa6368c2dd859f18fd27e668f8d2892f30a642c98db91b2e34fc6b6859f19020a7c55c42998b26165414c976c92ef3384a3f8d0e87a351fc681429b8c5a1b1cc2a429992f217e44bb856d0de616543eb8599046608142c98597093e125425383d12f6a33944fc90ab05320a6c66781eb16f5333e2ca8c5285373394577429999b235446a18d4d1a9e333c2038041025a2bbc27c8299053620124fcc7d70b2a01144a98a3711fe51f40f589f91aa233ac2658d4e99cb25dc31182330c5a3dc467289e5238133962fc89770c46127c11984a70c5a3dc485585950fae16641028289051612541a0814319ca0e6431686c724560da2672c62d0c460a2c9ad86230c5a0a24930838b06aa06242bd8db49947188c31682a7019e0a2a4bcc5930b2a328a4bbc9770b2a1f5c2cc8233040a188c316859312f20a24651c41d290525e64bb862d0c4616543eb8599046608144bc869d0516033c2fc86f3194651f46da847b0ad1328e09c94c72a0125e62ca87d70b26496492249779b221f5c1ce48c9a66e5bec9f747d78fae1ae465188c912271a7437b48c99946244c35c861b0e460e1c19e87d71226186c8db85930d72258406d91ad11920ce419782930e460db44bc985312ee596c49349799252596c4bc48c9918e2324c294ca38b32164c48987d70d7225840ee8ca3194a2a8a651c61b0d721c8c0c28720948715242314a0b941635a2515cd17049a346a505c5930b3201ac06a81dd194528063a2872e9227282c521891330c21f5c30d8a0101aa4f3a500ca011417244cc3087d70c46186c5058a2b06721a7c069816d19ca0e2a515d861145636041be837f067229a2505c7d70bf2282a672d12b2bd5282ec308913006203544f4896493270dccb1e4913b0c2244ca45833913260e2cc348ac293270e2c69e837f1b0d244ec3089132916264c06d8ca493271f5cb3189130352129c55a49139226264cc3095eb14561f5c2c9948b06720cf450588fd11fe2bfc563980d3095282ec30833d067628ac3eb8593052a282c6b485f92359282ec30833914561f5c30d91df052a24a49e78d689327598cc308a2b0fae18b4363861b119261bc1b58319279e33ec0c98d0c92271b1c1c6912b12a23394363838d12a244acc3087d70c5618b42c98bd5262a0564a95968328c6249c5208a291416264c0e38912acc71f5c3639663071a44ac94889513046058cc308a2b0fae186c69493cf867a4f3ac11c2a7019e608ac32cc931a2e093c6895663b0e2618431686c730e60da40a881552cc66194af58c931a36094468b586582a20554b31986114561f5c36386b930ca522c84456638b32165c0309662b0e761c4c308a2b0fae18b436383831a56058c1b5831930ca018402c9872b0cb60840a185930c36619411985f9279e46b449491df11fd61c6c308a2b0fae18b436398711192231cc37836b063261cc6948ce71a02066419e980d019e32bac39c6c50d8e1afc35c8175229e032c05b8495210961c6363862d06d261be4648ce5918e54aa656cce5195a065c680586d844e080ac35c6c70d720e2c0ba8300b0d31efc6c34d3d8b262b0c69e8b5297af2b0c1b88bd6b0cf051437c57d981b24f3a69dcd651a76093c64f4d3d97ae5f6469e58658c46186c34f5861b06e6184c31c58b27d161863eb86b90dee1a746cf4a2b8d72174451586f6b0bf0dfcb2e585d8b2a165c26e83f8b0b714cc5f64f47a3123d1ac2cd04327ba29fa515c5d10c361f5c3118a2b0d3d6146367985894570a4c19798510fae186c19c8a2b0496614a515c593125228ac1be91efa3de1cbac2cd1770e5e0df45345857a2ee55acac25855aa560da2c29d1b701b62592c28c5d114031f5c311861b0d72290c520869f12c21bdc8db80db14014dce36385950b320c9c42d93729a3f347c68947578dce1d5a69ec3751a69328e69e824f19455f6664181c7158516fe37385bea78318ac30d97d8a12308b4848841f2781) (ReplayFast.packedGroup 6 0x344c68d87e586060b7459a8d7113f107be003807f01761b14363877701ee058492682791a39013e03f804f1a2e348c66580c101be32bc6c68d21012b132c0f7404f800e18ac36286c702f60584c26852701ee1ddc0278095197a132c4bc4095899203046b18cb509963582027c04f0fca25e40608c8b012925e66468cba8fcb1b1402783d909d202540608ca901be07bc65e4777806216642cb8d0c83df013ca7240959ac633446b280df23a630bc2978c26800f01fc025841915fe03146488c8b196a001c6b08d1719da358c26581ef02ee334406f87c9012a2a520f7c419078218ac30d8463191e3592003cc91191632d45f7807f017610641e085930b2a35c464c8007060e25e48428ce71a4634a469e8d210996317a003cc9917de2bfc05e807f0176001c6439085195d001e64c8d711922322c65a8bef00fe012c027804d0176106464d90851a46345469e8d210762132c1f387770fca001c0f74c9b99322fbc03f80bb210a339a64ccd7119223602645c6c5191613a2648c0bb17de4ea403f8d2a98bf317cc1d8d1e97df01fc5f7858b0afe349a5f7c6c517de13a4273855325692fbe57f80c5017a01fc20c8cb519322fbc6488ce70b06162467c8c8f19e92fbe20c85951a4632f46b185830b1235c46438cf91b4e4b7c2248bee993310641e0862b0c36118c2c48d2a992315b406280bd00fe012c0278419192232bc68b8d211ae2321c1d884cb1a7a0f9c3ef87ff09e5324620c85830b1233e46d88c8f88922f7a57fcaff194201fc2c18c92991b32d4645c40f28f92bfe57f8c9b196a2bfc64d8c8f00fe324c20c83c10c561b1c30d86b9191632440b2816308c6327c39491c702a6055c8239710991706646c68c8a95ff328403f8c9315fe322c64c804b009e32742218c8f191a037c3e48418993b11ec6478c8d01be495464e8c958996539257fcca100fe324c05d80c1192a160c0d88d710d72050c57f4c9980fe324c05d813d23f23282505c41b27b101fe03f80c3141602fc6458c9904f25584650407f80fe282c5c5cd711fcd01fe05f807f25c632ec20c8a0b1ae2330c2cc85932abe32c42cf80310176165420d8cc119564c5465985bb144246949b98cb706122e2a660c0bf00fe52f46605315808e25e48d29372a5c702fc03f92b508e633026c6c477256901fe03f8a0b1b1a458a95ac5950b2e0a3a6c6c07f08f63632886c2790161363650580bb1b1935c620e8d709b1b02c413c8d8c9acf0ec41f14a0b818e282c88694771acd34c6105821d043234c2938ccbb28e233026a7c40522a534c62c9859903ba34c25a6c0cd169933c66a78ce519e149460708754a347128cc2351598c4618b42ca8599044a080c102909b062e036c9384cd3808a334a886c0c701863252679c131024633ca7a3d3090731353e020803f1a9d36764068c689ad335a46ce4d97975a203461c4d95846642aa20ccd972aba365c20c8fe69b1f16049d448b38c8a0de44594d818d721bea6bcc1212ec135ce09b81b09ae3164c2ca869d2395339618d8ce49ad3369c2658cf49abf0de438e4d578c821b3c88d4ca3808a03b46514d51882261726a6cbf9029e2e626a5c6c51a8b011402484e89a672a24abe8a849a334d646284d0d80864b8a669c0e521d132e6072878c95ab010c56a4cb58b2a165cbf04ca38b32165c01897bc990f088c13b910c98ff01e40628096980b15fc2904b4d84f249325a5c57f0a092bfe0a286fa800b001404b4ac784a630120f6c211061207b2534d057222d282e05f80c71969244e65c8193032a32aa3ebc043008e0a4214cc7d705322dea17fc61b2fb10a6617f8a0b0d720a644894a0b853261024bcc5950b32088c1024929828a462247fcc871a310bfe3eb88ff18fe2b1c1cc82990d72612417f8aff11fe31fc4bc829919a61f5c2c98595070629a45a68b4b30a221bc40c941b16a2282c49498371b3e328c9d44a0b8d7234a437d8a0b275131fe2e88c7e99a70e0c0d48b449973339c0cc8cae92f325e457f8b530c5a188c47f82ff0fae16541c18cb92106468a65cc2ff12f22bfc5a9838305321f5cc358399306131fe14c983896135f543974aff85320cc46ba4ad5806616642cb808701ce009a563c6230c5a0a244948d8e946b053c29792b491ff23fc17f8ad5070629642c98aff053216640f08a35158d2b5647f89791612164c57f86cf15aa58ec52c497985fe0e2414c89791ae60bfc3eb92509403186c35c872092f30cc459e49298b2a1664419c22704090bfe17f8d79053235c44948a0112f220cc14d49798fae0a644bc8d711252249c14d49798d8e35c42ca86b912f128063eb8398925301140238d4c85ff0a642c982ff1402005402d8957125204146694a0185fe28044938a6906e20a6c58f4a0186f60dbc463829b14fd0bfe35c82990d8e0bf42c9859905fe264e02e81dc85ff1b1c47f862d14020da44c986c70c5a23fc50083690fae165435c829905fa420c31182ff15aa60ec8d142ff85321b1c35c82ff05fa186c1b88ac30e5260ec0bb8d5694031f5c2ca86b905321b1c17e908305fe5ee4311862d0c36039c874808718fe28041a2816b0e520e641488b0894030a6436397b90d720bfc07390e90fae165417e90831401321ea368d1498ff0a6436397b90d720bfc07390e90fae165417e908306e6280604387d70c46)) (q (ReplayFast.packedGroup 6 0x606439591d51a920e5a156c057013228e449c866d0e06209c0308031006e019411b863f038e0ab45128f9d1bba35ac36b8267199621244c784452059099e01a80372cca16d431b95a884ab0ae49b5409980ae24e450f840d046e19b414a89430e6221f48638267196645fc4138f75006600c401a803710820db47a88e6f1f3a37746b58d9904aa02f403b812b205e111404c875f0ed603f2659c1e5124a14548ea8a3103d6252a4a1ca1f00ae1b944a191e91295250e37086e5143e209c327943b123a47544a14a1f881a24e414a866d00ae32cc3708cc90c9e1ca44138f75006a50ec7a881c7143d33263428a3119921454ac281e50f1e475c4b64cb3927210341bd868500ae1cc443e88790f2a40f4ac2885f13f2332445dc387108110362068057118621063278c84881b015c46183891122193c1b68939104e50ec45d911710f240f442f83871131015e41388df1082345402b8383081926e601a80372c4d015e02b865f13720a5c996863b12f926e602b8891265a348443c489586ee340a420c8411a3e015c49c8cb3112a0a744dc4d1f8d9a1b3c66589c89967015c32f95269373015c31d865f224225f643e88190d1524e641388de925f209c44691211129210668a80571a3e210416190392f720db41978935199a229a420c97d1a3e015c48686d1125e26e449c852b126a210493c49399a3e24343688057251e24d2497c0570c76197c413800f0a6243fc659911d251e24bc49c96b5128534863a2939a9a3f475402b8d1f10f21d149cd890c9a3f5dbc02b4d1da0465dba68ac82711be015c31d895d11670dcc681484186da00cc018818f02b21efa02bc9d7006e20fc41388df114e015c68a89c906fe08dc33688410e061cbcbeb886f220e597422290371219015e420844300ae352441388df114e2724459895c80af015c006800b00225c6a68ac6d11219343633897fe908321044534d03847a5fa2420cd030db225f466589c90d9e209c46f837f052a21048f7895d065e0b0cbdc4d03904e237cab9890c99f707ac8ee4ced806e20fc28a8a1e99d30adc6544cdf944623fc4c54cdda0ce5e8266dc87d10325c9266cd183110220e2666c29f234e0aba665c035006e19542db4cbb8dca0dccb5649dda34e44d24e8c64f2ecd26ce32f90ee904f209c65d91d5136624344ee88a7208621bc43391072046445c4e8951d272e5dd44e44827914e332c65d91d5121a26cc66689d10f424e5c4eb85d10cbe209c99b4ccd9976475448689b3222e5fc4b3a895c99971ca44e44cc9806e289441f8a38998700f46bc4cbb997626cc01a8037126a272441f86d713ae16d42e888a71983197c87790e3055d32f62f486f4997724d46608935197a21ec43c87ab207a229c65d977b13b932ee6dd8cbb038e0adc369837b26c1330641c89b2997b219c81189b3107224d265dc90d12ba32ec81c45b38c9a16ca481c387120532ee486838512b932de13a8328996b0df4a1b4cb3884a14c492d4cb1807a48ca657d12b059244bc0ff9018995736a481b4bef97de118a654c58f237532861288f4e993f46344214c9d8c6e190431d96651445326e31d871a9933191c91f4c8f83323a7a5e8ce251d4206647734a2b8c761b4415c926893833b7c5e88e969367279464789b9222625740a7800d001605740318863022a24d44e0959b27fa26ca4e0c06300c206c451589c099235e748659810991f018c0308681281627040d481b1001a218cb458935022a4fac4d94c8d82e24112643d45d0a15317e9fd880e97df10bc2584b47870a40e2515c1a91dcd27e64b4872912e525e64a08729129520f62c7883d0f1e3d1247fc65511fd24469cb81ff0de60caa47fc6d72cc91f9636c82c12c2d1ca636d9744881b1b6416096ba83df011c02286c90659072602380430c66189c14840bb876201543f3938507c50256206972a809f07243b794ac80971744be9400780fe106436286c70b26166435c80070096339c0b9816102f2332407b8cef0eee32ac060804f19da33ecaaf8ce9210e317a027c04b018235c4676404b80fe001c0258173009e059c68089130b32164caaf8419078205cc6b889f90d8e059c316817f06d2346c30d86b903021ca42ca8c870eee363469e810117562d1c1bb8c7c809f001c025816700fe05cc363862d02fe0da40c0861b0d721ca468b80c1195e1ddc6c681011a36013c6898a2b14c22a841bb8a70809f1b1c2c98595290e42eca3c832911fe34f45ba404b800e01fc025816102da013c68b80c1195e5504693404f80fe346c665841907821b1c2c985990d72557c3f28d128097001c03f86c50d8e03dc3bb8aff0d8a1b1c07b804f000e00c402580bb0c56164c2cc86b902f605e4c268527012a03042c5841b03de557c6b89315210e24440cc8d08922310641e085951a32471c22193c121d2012466d80490832037c3e489111af60b7469b41ef8332340a04ac6c50c5605ec2938419309a1ddc0258ca9197e037c2c591c708861f24938404f8d8e001c02781ef12f22fbc0bc86b90b32164caaf9087083235c404a8dab19ba34e46bf8c5f8b3e523204ac5990b26557c20c8c8b196a35c404a8ccd290253fc66f409588320f042c980951b4235ec69b8cd92919025606f809497df01fc57fc9131a0125e62cc85932abe10641e086b900fe1b1c0b0816d1996) (q (ReplayFast.packedGroup 6 0x604c48688be801b002c36c8033006a47840188973001a0dc4461400d80c200c44b9801112960194413800f040223e402b8a410e5228c4b0285e70a2a003451c40618062209c8ed88f880234754005400d8062209c47c829d0d0a209c0308065056200c400591d500ae290451286390d0a209c007806500ce00342fe867924be1744018882711f2015c520801124162864af1884910a640f43e98063065e0eba031c031104e23e40058033006a0bec8f397b8802300c402b8a410d0a0184008806707ea5d54258400d8062252c0328827001e080447c80571482581451885d303d63db2005c031104e0184005803500ca092c23f8063016a224415888db0ba2003447c8a39135a263c4dc829d144a23a4461400d91b617444488035006e003445c85b3130d22e6448800d0496262c41388d7053a236c0308065056200d401b97b0801b236c2e8882700c2019412582b1006a00dc4dc800d117e223445c829d2f61003646d85d11372209c030806504960ac401a8037001a250c477400d88fe003433186d12a4d003646d85d11372209c030806504960ac40058063016a11fc006800f002200d44d48a23302623a60e380a91c4d236e125889108fe236c47488bf23be337a474c8db112211fc01888df131e230c8ef88ff1449237ebc4939a91b7209c125806308fe00c447c88f511b61b44330942d1119233630c873a918f25ac2e98968914f1b441bb917291230184033824b00c6110c25644458da25c4a031c06300ae092c51f80311482209c47e847f273621bc40c95230ba200d401b8445145216ce36b85b4888b015c41388fd006229049cd886f0f2a561446340638496018c48680630496209cc0988be80c716cc9058031104e018412580650562018c2228a188b6719fc23f8827001e01941be920b0b6618ec9cd886f10e620643e983a9075a0cbc19881a911d224f4997952312ce174444d88a72ce2080a2d9d20b08fe0df4368824b142a16cc1258a15104e018403282b108fe018c0198035036206a473082db1e0916ce1d491ef0f9a487c66f447f8496248441388cd053a018403282b1001602c423f8907015238ca23fc057124e482c413806104962484466829d00ca0ac40318919088b06c48e2424b8b6600c423f89250e02209c4668037107e17a448d824b123a1b3c32886990cd224144488237052a0dfcb2e97d7088a3e722d9c47f0b66209c4668f7511220a547d445b388fe209c4668035006e17442d9891b1eea224414a97b0914f018c006838f288a0b24a8183268b6700d401b85b291370e3c44d447f8062015c4138037107e11fc52088f9144a3dcc36988c32fde56140e3837b12e61e4c1c787ab26c6252a23fc037107e015c413806300c2019403388a711fa46b423f88c6914f00dc41f89c9104e237c7b988a706fa1b44bf79585038e25743c9838f0f564d8c49a479ba7de071c833879a927314542f48f73062e1bda23fc6d130ad00c6413806100ca00c449c82b08063209c4538939302611fc018803512f33e546ee82531ea124e6420847f871211fa486c82730260a7444648b7829e12dc2968c86907b46443f6c4250a5a45b2394c23d1ecd11fe1c38979125e1b5441e8709104e018c030800d0016003c03381b10e52165433c918f049211fcbb396430c3e0574bef950b2996488a23fc92f231e4a0c33c85950daa1c24006800b00221c7c2a485410c6a110423f94b10b9e131c18e908e8e5324343f6892f0daa20f4394806300ca019c2a096d52d96141491c47ed80c6018441e81b106da0034005815d2c86152449c832f0fda0ae445b4939925e1b5441e806300c2019c37c8505296212aa45bc83d0e52209c3f68939068e419c3e591f511d22834bf788b68fdb1c4441388d313f21fb444c49e58da64c624bcc92f0daa1ca4413806500ce26741ca8f732a2524e6413823d04722232497c05713c920f641e892b8c9e5e12481c1eb21ad20f6933805700c2019c4f2920b09591daea6586cb05ca268a206c64f0ce61a7a04cc6451079015e49c89030ed6015c8ea8099112252cc156d18311025dba04cc93912061dac336863f22f2211cb33405792060d1449c876b053a209c030806501320ac415687290cda015c3958035006e0e5c7a58f971256211c49788b9081a25e2497c6390b3e578a495c903127219b48119179125d240e49c876b053a209c030806501320ac4156866d00ae1cac01a803712062d1c8ea89f911320e5c4958f4b1f2e44842cf90f09207240c4534a1f8daa48ba481c2ad0daa0264481836d242e48bc03080670965240e3b5863f127208dc14e882700c2019404c82b1055a19b43818031006a00dc4818f491bae3e446ac8a1f038e167cad68421088a241432b8a42943f0ab4413806100ca026415889390ed60a7448180331cd600d47a487290cda246c16d89dc92070ab402b8903143e0e1c4fc490392060ab250fc76b1272561468e878e8ed7209c030806501320ac41568729127200d401b8a230ed625bc5a38921117e477c4a1d8132f611dae15687290132288c49c876b12425fbc45f476b813224e433691d5117e2514206c3712e190ab61568099104e018401a8065081a0ac47a8440d80ae026451c829d12710ab602b8099147224e414e8057081a249415688c2881b209c030806501320ac449c80571472) (ReplayFast.packedGroup 6 0x24d2874c6e707c2199c21484b7229a119a005c00b22b1334e0058cd2a1c7002c8d450cb801654aa862c00b307d4306005980ca177002cb2a50af80165f9a851c00b2c95428600594f4a137002cc07508980165122843c00b25491d4600587508b5f002c2d7507f801658a2838c00b2d19417e00592f6a0a7002cb3d50398016589280ec00b2c25406e0059592a02b002cb734fab8016504a7cbc00b2de13e4600596849eeb002cb274f6d8016565a7b3c00b22a93d3e00595d29e93002c7d5415b8016056a7a2c00b2bbd3c1e005907e9e0b002caca4ee7801643da74fc00b2b193a5e00595749cd7002c8e04ab780162ada730c00b21e5389e00595329baf002c8d24dab801653026d4c00b2789369e00590709b43002ca184d8d80164f8a6c0c00b21e935ee00594229af3002c9764d6b801645026b3c00b2285359600590c49ac3002c8a74d5f8016440a4b2c00b12c9239600588e4909f002c4274d59801640726a4c00b203534f6005911e9a73002c8744d3780164052696c00b2135009e005802680eb002c03a4d2782be03646934d2981be5392693c6d902c6349c694914b0dee1bd42c090849a53058c9948d270db20e644eb90850b161bd2693c00b0db2349cc06834130cd349e9948d1f0be6005c009801500b606c4be68f7b0732502c0ae40bb880202ea690cde3049e3d6268fc67320a5023e04784408537002c14d89c89a2b1b3c8be4ceda1da47ca66fc2072562089c37e4ccb8b1e1b4c15b885699931b1436086bb2de532ce93b97d084071a0433c8202995f002c20d9184993b191cbcd48d791ae4fb2453c2b9114d2d1e264982e94f30dc4ba047018e025f5a521c6c9215d1e0e01687829483008482f4a3f8aaa5daa51cc7052c6d28c63689714945b1c3c94f4a298c8255fa512c6491abd288e2cc97fc8c2b156430a47fd8cce1ff250cc6d9211124d60908934887710046b340678876019a50ac0cd221928361c68cae93f3165cbe343ed897e0fb24f3c55d2fc50b361669656866f1b6419b49d78db24aa24e4c6d9252d26e636c93e4935b1b649fa42fd8db20bf24c7c55b300d262e35b86b90d760ba24c3c13f02821bf24b9c7072b3925be38292f492d71b64af349698dc649aa4b3c3832d5d2576382959e92ab0ae4b96494b8da255524a2c64d2a9d1b7e31f94108b631b7c2d849438c56556a17bc02f05ed25061b890c0927b002c20f823114f124d606f80fa925f039c09a811725ae05ac0b490472522057218dc31b2491181e3a2903d05724f743038346924f1b8caa947fb896e134498387f10ff524961c292909243195c850491d9da20664728491b832a380a48cc1931da124360a7933122d9241e1c39450920b26f429789e091ff037c09087c891fb016400980a091f31aec27448f592be428c45548f18092011425e84e891df194c9c948e980b601640d848dba41a103c8cc48d7801619dca2990a70db216ba027c1b3009d0c0636c830091a7136c95948cf827203c49c190be90a31fcc42848c78bda47f2461d0a9016e02cc25884ab011219dc8d948bf8016535a1e3c3b108020f1a45cc22b05e650f49db48998282041436c93b7082e1bcc27883b705d120c6b4985648b7b16f441884669123002c37a8a0f04664a22446c00b20e21a74809487583523c1cbb7485b84a6026a413c0c329b51ca6a8e927a8d87108c33084668b6718fcb2042df989a23241ba8239189a071c32285d10b665fbc57782df0f5a1e5412c95810526315c32786770d3d0b7e15c8c4d0da60b7c2dac32f23ed16ce626864518b20d144f39859069b0dd411c82b9038e1b4c322886f10da219c88387950f56419c81b82592f56613c171834d0812086c095925088ff002c3619193227d0ebe79583a51f650c0e09c9257217d099e36c82c70605019e12180af0121019636a80638ba21bd2030c35501da0cb201bc00b006d015e00580db006f41c48d286f6806b19f4a8e95e128a65762018c64d0be64e1a008c32710b60ca2007c00b008a34b2006c55707e9002e02b800b0db2209c01a8037001e234c00888cf001a23bc9da85b50c9a00c444688f51b76179c3e188f110321974133400d80ae209c00788d30022233c00686cf2c762232007c00f125e015c005882723aa092a007c00f006200341b9823d00161b6464e80670e5e1c5c35391e50f8620644eb89c90cc6099a007c00f00ae2262007c061104e0a54006837f125e015c005800f00ca018c4b486cf23de0cbcbdc82c104020ebc4b78663285a1744b0288c6875f209c005832f2f720b04497805704970e547b9406380c208dc14a800d06fe002c413800f00ca018c033872f1446475410089410e5233b2033c00b10ce21cc83387d3068e0ea415a832f2f71018e11b800d06fe1924005806327e21c5c19788672f72419c15a834680c7018400686cf139101860308035006e002c36c85b50ba24ed43268ccb046e0a54006837f0c92015c380896f12aa198c133942d10921a8c3a287912f3e503438d4061806a00dc00593b50c9a0a54006837f0c920184031963b0e2e251443982c10fa651bcbdc4063806a00dc00586d90b6a17449da864d0d4e47943e191d50bce46044a288751459018601a803700161b642da85d1052a00341bf866304ce50b442486a72e65015e6a4800a806721bc38d4031904e)))) (q (q (ReplayFast.packedGroup 6 0x217e1b7885e9db719f4af04e81a33a0eac0918131099d323e0ca8c8e9c13382476d81971d01447629c9228a1e700748794205837e0812709c107122e064c0cb8e1296ff1b9437086e316fd44360668074a2071b8491e50f380360b4a5fec5d317f94196023822700e93786832976e9bb70ae43cdc3750f350d3e11c834e95bf198c330865d15bd374e30f8619008601242434ca19bc2328412682531bb532866508dd291930dd446450f18b3e2a6a16fcb3d15460b7c5d850ddad4a1bd23ebc6210c321f5a851c5e72e7932ae2e890f091930ae446493ef0ba21f0c3e086fd220e1eac1978caaa113167c20485e29ec70a04854863492230e1c50f47138c0a1a94389850886570cac48882270bf9392629d81591a920daa6f6c14f21d537ae16281dc9bcf12f48464dc598ea3b0a6d7c0b9016e007403582009b0712dc83c4c638db20ce437b4bf1871e1cf25cfc2c106724c74bee9328971f0ae41b7834696d310f485148698aea21a438d4b0580d20d0a42bc2b70e0a12dc08688570f624cf2581c2c106720c0256dc1c5065e0bf2569c201044a089c37b4a798e0a574251ec65f053e289e8bc88470d1511ae37283730576434c2358867302128362a78f6c93ff19f4120838d03fe44ac50695c1010e0a424fac22d04660c024f1c63d2e71275632590dc939f0ae465449c787b234324dbc5e52dd126c617781da934f0edc1e949a18a4e03ac082499581be52524adc029018a454a30ac0cb293d18368fd88388c0f0ddc3034113897a41142ac81130c29182630686092dfd2556a6c81169267056484448f3853e0a5456d48ed8b261b5c36548dba4de1ab2458c6ad0e6244d488093108b47087c2d1489d9bae582243bc14129b91ab643f873110fe1ab489a47d18bce1dfe36b86f68d5b1b8c37286ad10fe5dbc3e8877f222e313c3e2860f0cda19ac46d88770a5a30445bb8a0d225e22c46318bf1068e1b541b6921690ef236c335860f0dca1ab443f976f0fa21dfc2b6872b113a1f1428388ed16d2159c43b8fe1071a2e7a476c87f2ede1f443bf86e516ee183446d887f222e5dbc3e8877f189e19ac33686e30dca283448688b091b71f443bf97a48fa321fc438852f26a11dfe3bf88ed10fe236a3bfc8f3126623b443f91170fa22c0c5d58731226a20e4355860d171a4a44895838d05920db40a481a90a220eac40a832f0efe4f8246dd12d0e6244d441c86e311b524ce43f87c5266523ce43f932c91db274444ec8ed113a23cc38f836d10fe445c3e291352626196cc1e890b8daa17a48ff963123ee1bd420d814700ad23b643f88ec91e7227443f884111db445cbb78c4f225a1cc489a883918221b8cbd28b77225e30b246ecb1b14f64cdc5e548cb8d660d2244ec52b10fe5dbc438889d11ba238c8968731226a1a842ff866d0e2a232c46d8c2518c644bc5c748e390fe4a0246ec87f1071232e5828ae31dc62bca44ec87f107221fc89a852b10fe21c42ff889d269e1cc244ec87f0e6221fc88b89ff0c1e1f143568877113a232a46dc66d0bd25e8c771971f0f422daa458c8b115a523661c3854a9197445c5d5976f10722f4c3d08b5a91632e7c5ac912f176d22764ff8bd51719225e11c865f053e5b34adc48898c321ce2443d1e50d4e5f42380c66f0e011e661b98798910b0884b154883810602820fbc1f70bda36ba42fc3ad1b4a217a3f5c41d0965044e99c9115044e07f41f9867b2c621394b918113027634f487184868f531b4c0e38a790f5225523ccc63b0e3621bc4338873218e419cb35444d8e0a5d7a218c431077d0976212925a80671134019825c84af13ec7a9403384ae00ca3cbc66521cd00ce019897b093e275212bc9cf0c761974014802d114a0dfc14f82570f32214c345403380660dfc45245b181aa12b22d3cdc51bda132c6f5453784560d0a12ec25d08990a6e1c1829a84bb1e5c4db89cf0fd6256c29b88830b4e09744e386d1110e278c48590af2eae00940eb85b084bb2294014802d0c9208e48bb956b04b9220e370866511065eb4b5386471139220e88b8879207a221229bc5370dc2199488b8879207a220c442c6a7068e08e44524883ad4e229229bc537282e00b436786d1110e242c4d889e3138e42bc905855103ae265446d83e11ec514de29b88832f1e278a441d417111228f44fa90af2416154400e89a7244e236c05c83e11c9223ca29bd7d10b4e21bc436886710e6431c3d590670fa6379cb0889e3282e1c3401784192416154429b9753271e489c46d8157110a238c46c88ed11960f848798f488fd7221c83f8159005200b4452890b0da2410cc2f886d11ba1eac895936312651e5e1b6837f06e622c44418e97112d16960178d831f81113e1f08e488067191c2988033089d11364e789db114a43fc49591032e962754014802d053e095c3c9878f0f2e1f743f585a5089a408c4d0920b222e289a881d26712f543fe1b68a1e8b4b18e42d24cff8dae1bd2226c029005e108c31e844c99db33b467f50f78f86431c8e850f581d25752879c02d005e3fac2d68f62a1e30cbc37e444f805200bc2128531089d379e016802b06ee5c0a2d2c02d005e174c2d24d83805200bc0158de702fe39e22d3c6410e5e360c2d340338fd200ca2d3c02d005e1b3c2d34b0f86fa0dcc5874c7f818a083c8e78c7ea1db524c16e87870eda) (ReplayFast.packedGroup 6 0x4fd6826858527694fae3428cad22ba1ce49a793e50c321cf422b97671b7f4fac0c44dbd9b7a36fa9f2c58b27694f8e91382aaa747489c9d153e18b0a12a29a7d3e5195a1ce430c934f27c64f84656873d27ca06449f5c35507153fae20484051fd539c6094812f1ce14f969f0818927c71614656915d29dd4f86656915d24a94f166478f02a45316dcc224f13a4523c4a9dad06b30591cde385873726e54e16be28f24a6e71b2c1af9676a6d7399c7508f3111fe3cba9b2ceb3074a4702656c57f195946b68d68eb2a6230d548d950cd828e141272cc0bf01863702656c685083614140a3906b028a4eb49889541195a0acc0b89311297e3962656c68520d64a24988982d0aba491c20d81452a824eb42828147056652fc86693d1238232b4759435986b24d42762ce45032e3b129b0c51d2b69433614f91c09cb3433472c91c0a6b3563c263535185ca0e2a3b5c76b0ded4d3e36a872302e21c82988c57f26214cfe78e8ea106123c32999c3b7098d4cc637894f305d243d4263833f0032239298cc6d70caa4e1c07493b70ded4c560de8200a6231a14835982d083614140a2847b297a051c9d682b31d254c1e68c925f25db4bb47d44cad874a3cea489c913195936f60638dbca5ef444c15552f58716062a92fc68524bd4bb67b785bb1f3d413630c904ca5c70e847db52dfa55a26442968a08a55b261450d853113f94aa639b8634923b247478052a584f244428d6c3a12f89397e72f91aca4c73cac9318ef889031204bfb529f832a390a94bc1412bfe0f5c942802311da0bb40824e0f8db20bc437b4dff8daa0e2487a493b9276383c0ca81931bfd23f606988fd006d38265e88e091c2a065c7475289883612ca93cc6d9071546ee36586f705ca2672134c29d04d13a4e6fc8e1997a20e947594e09832a064c7034df99c1238640ca81931bf1386670c81991d2523ce342967d149e14b44794eeb8d0a444c1c3925e9d57033401b491992323cea745ceab2bba3baa709ce67074a39c248dd1bb1ddd246648c8f00922f3a2c709891b122d49c62f88074a4df3bfc0c98ecc85d70bac9394f8b87423e2a935c3551ac9497eb3e8abf0a5e293a92ec439085e152a91cc39524a22c0c16081d72471020604080a0a4af105cb3795ff250a4e1c47692332c5e49ca928c383072a2c0c1609704a49b145c2a5523f9fb214a2763c03d1d8d37ae30d862b08c50bee8528deb05f534e636386c51a7104660728118a47b09d415852398e7e5192745ce131d1548ceac891e0a45f44944e052299d5a064c7765223a0d64ea290fc13b0e165342906c41107f53e667cc83a51e5147f611895b2a3f706e40f051efa98e53140ae481f903e1a2a8f5c12924a147a636897d0a3ab00748ea51e78ca656c26e1c02b005e00a46e14ed3a74a5712729ced31ca5478600f95f6a3bf0d7c365431d837e0c7416951db88362fba8d4d1a91e25475e26c85cea3ab00840ae4d3981ee34e2743c59723d5383e70781971d0d47460c98ef6a35346a475651cfaa6a009a2cfc59f049a2a6a5fed0f302b92fee5fe8bfa9bef00f46fb51c5808e088c03a4e038076380a8e0cf151c66065c75751bb9e2a064c75751b39c863cac0cb8ec29bef00ec6fb516d9c4a373c03b916ca21b010c8864dfda98a02824e0c9c11bf946b678a8f9507423e326e4c9ad2e9936fe6df8e19017a37226f9cc8f1be546a60cb8e30a34b08a41178300a0bb105482e4dbf818602fc6df49738dd625ca523d74d148e158a347c1ad035e01d2346c68f0bfe1a32527c29f053a293a8b6cdcf1cce45b4750505d81aa41728cec52f10d12fbe5f784b28b431cbc36785a0948f19fc99f48f391e60a745234e5f8526397a8c9c67d2c61397e8668e5987460e7c78e412d825204b26f9cdf31cbe065c72c5165848645941455083840a420c8454e9b808e3a6a8c6c24f013936f606080c51b7946160c4801b0141043e06f810ea2ff0a7c54d400384a2000a8beced7032e395a769c1971da53a6e7138027036e422a096c12d02423a6a72ec12302623972447c29f053a223a82ed4c529f93d067a083a31fad353e0208d4ea04303542594f778dae4172791c13b0a09331666294cd1c0a4b5a78dce0502293b7e78d8f13073e3c8a76ecf77041e3e3274ad3910141332626f8cc89d0b0b246b34e1b884a4082706ce1b1dba066474a4dfd9d0a3b7c0cb8e0c938327040ca81931bf9381626b94ce991f388c64781931c093b96140928a9c473b946478e22a2e74214c3381b0a2db497404b515982561d52690cd210a8e1b5469087210c32160c39c51559c663bbc0cc8eae9a4334847a8c14327cd375610b821b1ea1348636a93e90df125e64bc8dd51a411ef611c83711b761ef436f514f86f208e432496c3068d45360a7913720ce4ab481445af8dae16ba8a1c29f1495332e41c86e5199621e28a0c63d10321fa422597370d0d44fe2c6912f8286036445f447f8d8e11fa871c6d92d91074632497ea839f1c14212868b109243e4b94902c809b010c8714005926a1db43b0878703a2073c0268004a243006c05840038056000a209c049082636524aac0db0d3a1074256432d8b5a429a148c4cb1a5105160a2850480c34a4489582c904820e4c3408325065a0a241488061027203344aa922aa23f45b40a7961e924f0ae41b786d1124d)) (q (ReplayFast.packedGroup 6 0x38bc43b803b0e160b34144817502d2134c3128e0f0716245c7758df8851b0b3401d817502d20a3443b42cd80760a24176428d807605d40b484db0ace11ec74942898e1228046ff41bfa6b63822095c399059a357c702403b89fe13f4342836d27ce06fc14480d528d6408422a93af02da118404f844308ca411c14686b90db24bd451680b1063a602c03a820b10ee137409585a500750c7626c84db0256245a146c1bf0d0a13f414493af208e4084221845528d60fb404f846102da035427f93e70dee419488a828d07060c74a0485fd00ba082c1ad91251b3e28b21adce690e1e0fb41ad887709ba3e94311848686b7411c23284ff09fa136426d803b1a7228b4095431d9b1a005cad8428d87160c74021828c863b01d471389f4851b01147898916851306fc27f93e70d0a0a2425490471ca50a2627f93e703123e64146848f063a1adc36c8e2302a205541ad83550c3a0134aa08477296e02c4adf81f3051118767f284db23650c7614694b1091e411c7cc84ff27ce062427e86f720ca0c740aa875306b60d5426b95cb016246ca18ec48f0dee3e649f3868523de47841168f3d2bca1874763938f06020b040ae94a913f6021c8d9428d9f3206fc27f93e70d0a38bc14693d70176136c93c81892daa4f5cb0b838b0fca0c72569c39b23650a3627f93e7031206fc14686d907160d6c1aa8ad30c4e2ff2569cad3209a2ff639d85a895a71b5c34293a50dda1adc7cc902b08b2579431a80250b52444c8c7820312874c1c7f145a98ace3f92146c6851c5e13fc9f381890656250c146432b9f3206243a9835509ae46ca146c6f70d0a38bc7cc844309fe4f9c195870b051a413439d873927a613649b2936a851b13fc9f3818909fa1a147cc86f71c5e06fc2d4828d09a6136c39b91b2865713fc9f3818923aa1bdc27e86850962016471781bf0ace0a346c697cd07160c0458194a9063b27ec8d9428da3c21bdca7093810fa20fdc1c5830116060b1c52141bf89fe4f9c27e868509de1c249298a01245a5d9c8fb86d5204212cc25486190c426114067904729623b141f985cf09b642b40df838903124e3c5fe831d06563aa44798de0837f06fc1a882c9051a2b4a7d2c4ff1f4907c60f883289f4b011485f84d721350ab615683489df71c241c54ec79df60e2a723c33f245a0e2a70ccae915da14bc57340bba08e5104254403b807639f47db8fa51ca23ff405d8ff08257497c70c403b808200ec72340bb8256030405d4e199e2a39c470c462f80823b1a312c6ed1f610be6312862f090d0bb686184d70db20be417686cb1b66329c9e84fb1a78e0bb487a461d8c3a18bc2314f99aaba37aa79ec6d70bee1bda6f0c685160e3784b3e4f13920a271277dc41b0966195c5f74ec58e1247dc9299767245a186430d861f0c42121c9dd83f33089394e8e396a0875f0ebc7cd4e2f819e60b23a9c70f25f1175e2eb87529c47491c1c54e199dde39bc7cf94af1f3934f631981c31a7937ceb7e8faa9b933b5478181991ca9371e05f80c71c5d32b67cc8fb085131864310828884a30a7414f8a4c849b09341288dc6991f4fb410482c505f927ee1af839892f318e431f8a9a81a332b48ae80d0913349bc79b4877a40e3cfa17acf3b1b9e112479740d18d0a32b49f180d105ea060438580d1195a1ce431182f502fe05cc313868502ce035429293b52662397a17accad0e720344342887705ea4f8243bc0d1195a1ce4311870b10ee27ec073816912f2413444c8e5e92f303444fd8cad299a21dc0b49227246e1a1420d84ad00d6394c0738141020a1b6439c86190e1605a494186f724ae4edc7bb91a91b9245fc4bc85d3153927ee43b80d1299a32b439c86230c4e050438586850a4a06344fd904d276a106c2509331191e1bb483290f505da0e0c194974c991f383c98c95d500460f4a4fdc877195a1ce431180d10e16063430c92830d0a27ec20f86ed252e43d417c9229095927ee43b8cad0e72188c068870b031a53349138e0f21ea1bc490c8e191e2521de34293e485eb06042a2887727e90346656915d01a20bd434290e281a3034409d82f5195a1c2c342915d0e72045ca5c86190c464f0cbb386d91e7a4acc5f892f485ef4d6c4fd80a081a34e8c06882f5195a4a0c342915d26ee483420d80d50962140c8d4868522ba0354256845b088612c49bb92270542223c783820b05ee05b471d8f3e92773cfc7628fff1daa23fc73f42f79be6323c711893b02520bdc77d50e388be4f82068c2f501a2162c9d44f3d8836162c9d74e538de6397a6e4ce531e791dfe7b1901e85eb32b4385868522ba1ce43148623269e1b643bf93292e9a27241618369271e0bd49fa83b721c50bd69a786d9195a1ce4311870b0efe4ca46e4974d0c520b0c1b4938f1ef6272419f86f30c320bd4975802521c7056426342f58de6105c942966f05ea4e1a6e4ccad269e1dfc99489d72e991dfe65687390c464d3c36c921f22ba1c2c3428dc927ea438c19c877f1605438e656873d269e0e0c91383948eff438c1db877e9b934d3c656922707061cf46e48339072937269a78cad0db21bdc20f83830db21ce43118619244e1cf49418dc924a248e4942944ea74732b49d153eb8c765494be8477fabca4e043bf534f995a1ce49f5934f0d0a45749fa93e508ae06429f5c685195a457439c934f27d6) (q (ReplayFast.packedGroup 6 0x189601d84ef248e18949eb89b198aa315c6218c39035214bc2b987490d591896923803b06da1894bc193d50292058c5a789b118ad2d3e6448c7717a630940d4912d1e5621e41cc903d0fca4c7c5a74625a48e00ec62a8c5718862eb43128c3899c721e44584cad823e1b5c32682eb29423cf2653c6411535323e3228dda869b21bc1a697d2991b19ac325823927de4dbc8c186a9240127d6646904685d700c436b883f05d64a1a4d8d03b1759013e2978c3880771a1401d841b28aa52c401d804f0b260a4c14c865f12f21a2c4b7cd1d108d254e4a98a20927703347ec827c8fcf5f9477b476b80863aaa13dc6d505561c2413d91cb23ee08bc3b5471f87120e1c384871f0a82159c34088630e763a1c02a90f308811e2e26e8b6907151b0626d8e0884f709ec13a85ce89bb12f4b6344778c7644e2027c6850076106c8049247009d0156138827b0c69013e9f48685009e015423b89b1236511de342803b083651549f4804f00aa46cc02184772d46089e27f8056809f1a1401d9013009d088e79b8ecd032e393a027c05527d21a1401d841b28aa52c4804978301b6088c88a804f09b226c423c80b1044e13740b4835523de0e641148b030715137648e8d8d0d823c4c68c8da70b7645f2113c41b20125154217845d02e236348da93b30c69013e51e80db0836010c027405589b63f9426e84db0d0a00ec20d900928aa10bc155827920d1013e23b96a3006d00ee01d822702fa013c0b88d0f1a56064c67e404f844e013c01d817d0d0a106c20c802f2aba188c31584c909b635440c193cd088635b46dc8d2b19c2368c0638d311fd604a402a404f807605c4342803b044e517c20f984720ca164c31190910de6060c0c28d751aa634fc6878ce1194a013a113c03b02fa089a3a1d2930e350f9e7218ec303323be21acc3591c110f16067928885f30ec420083e6844f00ec0b882f90dda342c01d84db09ae089c37984ff078a152c384893b19590f16022870d2c2e32cc85f422d87321f941c5422785f21bb427f8359044e0be401d81710de613fc0268e92844f00ec22b868505f2107c9d8818302e2114c22e86ed0de608b411393a5078a1e2c26e84db191e1d0ca9d80908f1735546888ce31aee3504653804e8e8752dc0448c8e878b0be4342803b030615240b8845d078a3822360c6c11c22065c74446c1832a064c70043c5a74a017437689b108ee13b436086c9296e27d46b3838a86b3136c6db896e85f300ec0be8db309b60be479f405580821d3c02a878b0fce0f1217cc685007636cc26e84db0e864a2425480cf05f20d648fb8c8d991a152a3a1c68509fa00ec9d88db309ba136c0c184c90886115c7ff8dc320223e9c7f587429b8704a47388ce306b11d0e10e80c70082370c9d087430e9e1d7c3ef878b078a37a414f931a878b0ec41e283e69b6700ec0b88d0b8d0a342c6c6c87713622f42685c03b09fa1a146c68193032e385471780cf136211f425991d11a1611743bf4d8d8d0a3a3c0ca92071362381a659d6e32029323e26b84dd077e3e925feca01121636c2521c41907824ebc6f584a8948348ac51ed7791e7d26c623d8e2e92df24ec7f24943897a416a49dd3c31e35242e86291c691af197c659489da562323a111c22324791d4e062918c8d6f1c14b2c45a18c821682312c52f1bd91876327890a8b7b18f451e45a5808e235a278c6e72b6d11861c18a40821f04840874455825239721f6c4fb2c290d6e11589b086af04dc8c4432b931e42ea02bc41b00ad056e1c6815a863b19bc4b742ed8cce16f2146c70d1f550a263868f90840718cc73040bb9ca23cec0ca8f0081633c3475381971c5500ee144803b0de613fc27e868527ce02c406a9021275e34b48239339040602ec6d88f131a3205fc0b6809f12a6137469c42038e1e36cc789807502fe05b419f92f481770a2401d868509fa02c49d7902109fe4f9c1ac80bb02da21da05dc479302a4e441ab9350816313fc9f3803b0de21bcc34280b10e1a12f482380bb095238bc9d284db1f320a32058c28901623e648e38db0816313fc9f3803b0de21a14058870b296212a471793a5063a00ec3858359301200eca5882890de21bcc27e8189065647548f082ed0e72489c94182031c320fdc68c829d25d90bb638583590de21bcc269828d8ed646ca058c03b0de202c417890f50e1e3bea058c28d051213fc9f3803b09fa02c43878db3238e062424791ef067e3bea058c28905da403405891c686b31bc427f9765062a42fa058c4ff09fa00ec146848f1a5a0bb49f382890de23c4c4b28075031252a4115938f06b211dc04380b109da290c0ae8d6b0482070a1acc4ff27ce0a240c484fd051a123c01d8f1300ea34b437993390de2391c3a9835509aa22744a142ed851200ec27f93e7302a0d640c4428d89fe4f9c01d86f10d0a12a471793a505da0a3418ec2f121e90a3601d82ed08861bc4195828c85db159c6db428d80761bc437984fd051a135c26a8567031247848ea86f10de624ec4d884f0859b411c254428980761bc491697670c3e186450087090de613fc27e868527ce12cc03580cf05120a36365876b23760c548d9428989a613549e6403b8d0a00ec0b48289097a411c82d84a8851300ec34282890d72186caae86f7308e05fc8ed4289807605fc01d817502d21a14166828d2962) (ReplayFast.packedGroup 6 0xec62180ad0c5608b427e803b09de0a9c2ad84dc854f0a642ca8c4f0c5613742ac911710fe1d24b398a42845b00ec1638c42815b0a9c0569221059902b627e80ad045a0a9c16696cf0b521c341b693d705d61b0426c8d0d188e311461f8d5718811b061539807054e0b34b6785a927ae27d40ac84bd0e1a13f46c084dd278e187c31397b285d700c411482ea8b5308b46d182a7854e0e1c153822d015a0a4c1668c33138a553454c85a9188e1d4488994b1187e2ba4605858f046e0c722d4cc451a2230ca206c1c726c50a9e36084db059a0a9c4e88171015a13fc27e86d50ed616a2153c2cd0d82134c11680ad09fe13f420689c51ee60e2c36c89ad006e0a9c1ca440d845a103239ad1832a311b0611682cd229610361b68c33188e20345d341fd83fa009a1accf1307161b6411342cd859a08b61ac838704590d66116840d06b116a64948e0886b30d6411680ad125216a47b9914b29620d5495286c08b5308b405683590e6a12348e388d90b520b24494870f1066206c26d9815064d20ce164870f06aa20cc26d981506525a7c48b48339e6e3bfc44c8195198a581c7274735815a24a439a481b83523cda2d4c0ad045a0d642d4881b091a23648e38fe30e1e0d4c237944a90370d642d4822d070602b424688d9238e206c1ce8fe28b5308b41c180ad06b2159c40d839d0b51206e27f84fd054a0a9ca6390a12b7e1a744ce471f9ffa4f6c7c2440d897a2724277969718490d6611680ad25ee08b4056803b06da24a4155838306b22ddc0d4915a86b3315c59c81a90ae108b60568359045a103438586730c9e5a2ca588f7309fe13f438f82a5054e015403a94c50032491c220471f8daa3dcc1ca8961282910361ac822d1ee602b427f914b2312136c269867329624a94b4584fd071626b41ca82a5054e09ee8f78e08845b0d6411686d529621c2c05684fd248e0aac34092270e76134c26c90ad04f61c7c929422d86b20b1c2ad898f04590b1e01d836d09de0b1a1acc40d103627440b880ad02fa13fc27e86d50ed60d6240dc0ad103624a4149836d071620cc3f2839903520eb479487cd0f9615643a2902320823502419c29306da13bc41982c5174a29c42978cad240920ce1b68c3b101a2eba40dc81b06da13bc62c8bb1146a30f23c5c2a5054e01d2206c0ad052600ec1b6840c8e6f424cb8c440d98ae2eb4162c1a919ba44ea116c4bd0f1502b6116870b015a0b143398f7322965a2ca58911306a20d5426984db215a4f1c36a8832815b08b427f82c50ce63dcc8a5968b09a6136c05686d51a42193c20687370bf62d3a056c22d058a452c26d84d31ee619ccb4584ff015a1a7c37685fb27d21cdc5a7c04d1c110b1616282cd8076310a162c2c5070e0b14116870b059a19cc7b9914b2962444cb45835106aa134c26d93c710675d749f492190f73152c8e38916859b0b14116803b06da13bcb4b8c55187214bc902881d21f21d1438942c5845a13fc1628d210f72452c20689d109b605c42fd804d05991ee611682c500765d0ca588c11175a0db461c84290352053c3dc8aeb10c62ddc95b83890f8a2ce4880911f0fda14ac9168be8859b06a45e842c5845a1c2c27f803b06da13bc16282c70ce63dcc8a580ad09a6136c34f86ed0bf64fa402693731c110b1e62a8bad146a30e2162c22d0ab65b4c26e40ada296136468684d30ce6534c7b9870b09fe187c31086512cde0e2c1df86d9135a42b41ca82e5058e0b147b886f71066009c86080ad051508b61668b4f24422d3c25e82cd06da13bc11689c91b66311c622954d16661b4438b911b10ce31048118ee3225a302a6d9c4bd139230961b693d713ea30940d48db31b722cb45468bd9208614cc9494db9835244b46c6887916425b945404db38352304c828912c984b31646128bec845b2d3c1168da3988e2e9c6228db31b46302a6d9d54d0cd64da454c422d969e06a411684ff27ce3caa6d1d78313e9206e0d48c5917620db46c68bed27aa206c0a49067108a2a8a6c6c6470a6621a240dc4ef103535068118cdd225a2e825a7c2cd169e35041c38d7589de363461981a91aea20e488b932d1b2f2dbc61b89ff15cd35d66198c3b10f221fc3a287491aea15ca6c6cd8d188a34466cb8c0b1dc612346208d1117c5365e622836d0c4a44b443c83830e8a4f448218b329b1b13bc0d486ad0aef1d242bb4d4189de311c61e8d410a5e48145518cad903a1d1441d4b4f859a0db46568d1d0c9e47fc5a78ba7186636346204b4f8c9e47fc4e8852b09de365c5a78c369b2f193c8ff89d10a560db4277880d1a17342c94e4d1d9a3a2e9c6aac80d186534762778d1d174a06a466e881b903615da68ec80d175e355468e4d8d8cca440a656c2cd09fa0db42778bb1188e30f451a8cad18b128d62978a350d4e4a52389c71b0e261c626bbc6d1166535d61c193d120862cc26aac52f0c493546372936c9a830e1c62c4d318be63d92656c9d10712152465682de9a3b2e945cd8ee3091a2eac5c88d11a1c2445a687c4a32181342e3708baa947334543208a3910dd33f619f80749913430434f4625a1f6416438c457186621832166c03b09de18941668387070631546218be916721b442b842cd8c4a00ec6448cfd0a820b3267ec03b06da365c62b4c8986da31546218be9184b191c2998bd3835221a25a7c6e12539)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47921e6c6d70bea0f3214cc04300920a625a2c4b716893bde14a8aa69deb1644334844c87df1bac67441fdac9a4dfc1f781fc9047208c8774eeb8cd24b4a773c2ab1f353b7e41d92bd15013b5e29c89d09d8f5d8cb334ec5847a4dc263bc23f18ed3afe36c8ebe8be30b0418041f583ea17c42e54269847a09a275fca550df13af620783fa83ff07fc9cc4a398b1e28e2755c6cf17513a5637393992b5e4f7a53cc4b7084a29e2749c3b9011d0f7e3688c9885db0f8417643db87b60f7a747c72f0e2e192454d4e8d8dae500a744c24105513a1ea3491349ce3460c4398c9a9bd337a476f4e698c66070a167c245059e070a732c6d90ded398635d86f69b47368c7944de99bd23eb41d28f929cbb11540968e649ca7084410d8f6e9c9f396405e8e249c8f1b6468896f29c83368429340f581ea4d82717c22b03b5013e0278c549c232e442998bae80fb06e4aaf407980f201f46e04e0f808a04e44b2811a9c0b4efc1ae824701ee009a700d0a90d361a54a944cb78d76283c37a869d199d0c9e65b83269bff17a4c3641f18d9207c26fdc6f90d7a0ca202ac055073537b6a73801f29e137a61d18f8a926f24dc08689b49bc310242008ff69b47368c8e88e8c9bb7036c34e87ea9bb31bbc3654dcdabe200748b74dc381de0c7c08e483390663c7a6dcd0b11f3536ce7ea83a31f4d368e0c98ebe9b3b06540c98dfa9b03390475f81971e5135d677390a49ac31b449474d418dfa1be436b94069a4b102c2028ff49a3b401476884cb1ff91a362e8868c99b7336cbb74d118db24fca685c2cb065133f6c2d8c58998b03540404cad96fe1cc2653c6cf0da22cd2644c1d305f931ee3248ca698f319245404c7783f60a2a638c225262931a6310828a978b36c46d6856f1a552d1632f97090a21018e8278062962f1b5454349cf8e0e273a426c65f10992ace7948fdd0ade3f824fac2c106725c1498e434b820a3592095c5270a4610e42b4406380c6421c4fa812b069528ae31d865f26d10d2e1a59349162e3efc1cc932114550d2e9a48c5b178e31ec55986e304722c5c398903f06952c5e6348f2494572c5c5e48c7914562d1258bd03b178a2c5c36888d698d305240c9818b299a3aea4fac063210e27d4612cbd1183f0dfc1b98a7097a32a841b88bae93eb27d47e849ab93564032095c063210e04aa5a7c64926d106fe11f9794825704ac0df8ba6940340f43a2914e837f04ac5a78063188a311c81d8149031a062ca668a011f2e06fa5a7d3490257018c843812a94ab0d0467e412b94aa403452a8fe3169e04aa5c9c6bb0de92d3e2b48399092612644b24afba1821bd252ac063210e29544d54ac58946127403a4a5593ea15a4246849908e606a46b294cd1e6a3a8479884cb14aa2ee42998b92948701c4b9f4a01873648ba4cec219211120ce78b839f1e1d04ae72f869d0df9018e031899c813f03544414063906604ac04f8a0118b631ec63b865f21ce21f440c8c7b1566298c4d986d900c5027e04f812b86fe4f4204fca01238e316c63d86e318d212dc0958f4314c62acc2468c1f08525b7c43e887921f214440a4818d0316490c04f8101020609046878afb1e9241bc6384a3586fe2a5a500c56513573cfc2b79006825726744d5812b175d26c68808510825704ac4fa837127a126ae09589b11fa226ac1bf8a70935726c41b989aa936314bc5d2852f187a14bc4d88c2693eb3f2c2b78f2482574d244d5934913ea04ac5e349f5988e2e9c61489b1a28e21e481e8745229e4f424d5c5651f9926762b2900c91870e647f248338aca3f5240dc0cf11851afe76696391dfd17b606a8e948b533b2476b85bb1d4d121e7ff90110b763e1a1acd1d523c203b48e742ff880a10247f442cd8ce217b42e442c79e4e3af40c98ef4853319d4243422d845a3c440628dcc845b031c0618dd8844f181c3e690608257367463d40ad844e02b450080ad0256010c022817d02e2244a095c227015a280411380ad0d8a1b1c35f86b90a56060c0b88549030a0a6409584fd045a452a095c52b030605f411381710a92061414c80ad0d8a1afc35c83870d8e13fc27e82c70ed6358426d812b1fc90b1e311861b0d3e0a9e3798d9e853300ec62180ad0d8a089c2c986bf0d720e241c386230d8e165401d84ef058e0a9c14c42c79a162a7c59c8c492ade376a116c4db2a623582113c22d09fa02b431584ff044e137426d855928e60b1c8b090c502da01646f584aa858f188c30d817d0a7e05c4bd985fb009a244a113c0ad059a089c16380450086016478993a9197e34940cb8cf4858f0b3405686b9045a13f427f90cb05fe452c26d82c70ed624a448942ff859a02b414c8d750459089e1c1822d015a1b1c27f817d11b205c411382ff09462b1496e805d05520d0c6cf42cd815a16a416685a9045a02b427f8359058f188c30d82c68b5308b42d4914b09b602b40be8171044e1b06021891286b30d646d845a9815a0a64116836d1a390bfe11680ad0d8a152c113848d0ace26aa175d11726262eaa166cf131b610b1e34f86f305fe367a113c22d015a188c30d86b909fe152c2518227191108b601d8c43045a13bc163969707063092163c0ad09fa00ec27789b1058e52c452142c7815a188c277803b0d8a1afc35c89b10d8e060c0b88185054f52c439c982d1c5e136c02c8d60845b) (ReplayFast.packedGroup 6 0xfe00580070d72160c7d2400b800e16249f49837000e16247a8400780fe1ae40c2807f000e1ae40a386f3045e00fca43841b01b6002c02b90a108320f042c985951572254a01fc03f00fe164c2cc86c7072e01fc0038147105e4d9c01f822f0de6036c20d800b009a333c15491af0c361ae439184190782164c6c38ce11a7e2ae48d582dd169101fe01f80dd1a5500fe20c83c1007e0a6c0c0807f007e186cbb3829b049a36c203fc29b000e05a40a086b900fe14043b5862d049e18ac0488cd312250a6e03f803f000e02b420c83c10d720a6c6f58d710dee106c866849f29090a6e01f8007015a0a6cc028bfc853700fc003807f0c561b1435c85030a02093c0c4829b0dee036c2bf822f19ae5314a63852102b90a6e6b8807e849f140428186b911f906060bf8dea80ff060400380ad00fe282a0c0c007007e106c03f80ad300a141409d818108320f046f5816d278234e20c0c007015a01fc01f98050c365d9c4858180849b05a451b4181807e36c203fc6b9049a060437b817f290e01fa126c007007e165c056862b0b26186c2bf8181049a128442a816d0d721bdc00385011c1e1b1436380f70eee4f12126c1810d721bdc675807f0b2a001c05681810a02186c311869f0afe035417b85b083030a9c00340ad89f602b201fc6b9007e06040c2cd710ded060601f8d9e80ff10641e08593194900fe0038585083602b48664007b06e3f9c03f813f007e580c19c81812342322c2ca859928ae2b540b480070c461b143168d71178a0a2c4e290c50536291c031418180fe05ac01fc03f0302063403f82f1007e01fc861947b08320f04315861b0302118c8b0813f000e1ae437a9767117e471c0678916830300fc30d807f02fe1c9c06a9161027e001c35c86f5236e2f1411988bf0826003c6a589ef1e2635a201fc07f0302521c0c1862d0d8e0da409f861b0d721bd48db87231ae2002c6b681851aa600fc127810117a100fe01f8419005e01140248ce71ac60e8c6808c93049a31fa127c8bf019e357a0c2c419005e35fc6828d1b192e34d46ad8d47080e093c01f8c7e80ff061403f8007178a0d6c0c28bc500fe001c0c885930d721bd430d97670b32328c18297cd0d8e422c531435b8d721bd46b8861b2ece10641e0862b02da118c4e290c5238e60d469d8a98830b0614695430599aa334406f8cee830b1ae437a8d7100fe05c406ec3051ad901fe4bb8bc50c361ae406e87231a0e10642cc86b9030a0d6c37a8ce11ae201fc6b683f91a463404c328d13080e038445482150ea90fe60d4897681bb001c06e818708be152c5c580d50d8e1ae43629653000e1bd48db8d6d046654c40078aff060b0e8c6c340dd8d7203746b886f480ff01fc68b80c51925037600386c50b26165435c86f5236e08cc92280dd2532468c246800f1916158c6da40dd8d721bd48db9835046635b467081851a0e001c36286c70a96594c1fc953119e2358c6de86c1083200bc0228ce5060a357c697838b01ba1d3c16a94588d8346dc36386b90d8a594c003953112250f46271811a860b18b43638383060a0daa1cbd55f2115001ec1b8b8b072e001c3168ad50c4616542cc813f2c060ce4a2b828b2342322c19f80e70b261ae437a91b7248a12542538e6b298a1b044da43978c5a1ae437a8d71168e0f440c88233236e164c2ca9245094e163493080070c46335c1c58341067229547b8839723dd335e6c58faa968f1ae437a91b70b261654922849f198a001a360ce9f132e2d1c470439782b215441cb8d9087a3001c2c985950d7215ec2a381710dea46dc1199245092a129c95a951f001e33e44da86b90dea16642c997cd219633cc6c340078d721be4003813f0b26165435c86f5236e08cc92284a71cd6003c36040078d721be42b686230c5a164c2ca86b9000e0d0419c833f1b360624921857b0e721bd48db8cd71ae249147b88e6a800f341c20c856d005e164c30d85950b321ae4a318d9b031215ec2a386f5236e35c41199245092a129c95a800f19e2001c67c891300864f3ca2b83d12c7e36b2050c0d50141366e06a86c50d8e1ae437a91b70466003c07b87771225358e6cd84189a37346c0988d7e99e71b1c8458bd18f7e2f42668c4191afe44f466a4977883225dc6d643d1883234bc6b183d119a1339e6798ce69f570e0c865805d00b60d0a6c5c6c721960d544a84cd7872e335a683d491292d1ff661d8c1318a21ff46174cd78832362c66b947f1a0d3e9637a913f0df1339e691812719cd34be10a820f1a5d329655c8ca515353e6668884df21651a4e34997909f2311ec25442098c4206f41044edd8e1a425a729ce531db93e2e2b389430ad13a0e38783612551382e74181971c153e2682d8a429b3710042038d9a9f0f436c91881db004a0f3a60ec5950e1a10e460e403b807603427b2cf730acd353e1098d4e9eaf13ec9924f4b8daa321405686f89b9f39647278dce9cdb283c274420984120802463ce6d1f120b6c7a54209918e082279ec6c909d13cde7e98f571f86328487844558e1e5a1a096c4550259397626082d101ed396e35d84e6825b04b472e81271cb502d61048207003a01ac05a4f359e1a172a793c4ff09fa01d278dc5e71eed3c3e37291bf20e53c362f79270960b01ac5824eff8ada12a277dd0252215207e40f85748c3b19c430e47358e6a)) (q (ReplayFast.packedGroup 6 0x2a041bf80568e6b1cd461e437586ea32320a6d281184d01465ef8a9517fe2b92004c14d0012151c29d8c3a8013053400480511096151429d8bf70c8e14ac9738863177e2bd445393211681212e43192e70a7614ac5d2846d8f322b9a1efcba515ce229c5984051829a014429d8c3880a300240a6854500a214ec2958be116de309c08683df15ce15ec91343df8c763274b3393fb10950536004814d07be151c62a43df88da0f7a287cb9917ba41e456e446d88da151c29592e724162ebc609814f2f8111b640a9183102215142a38beb0c7a4b9c9058863175e304c57686611a010f7e2a285470a562de49058051182630bc8e184b70dd60434408880f27f61fc428792b9175e444c57642f1ab7605c49a241b58706275a0a6c0090a8a05342aa94b125065cec178814a829b05342a292bb036a4b9c9058863175a304483c8aea836b2ddc6168be92422043440793fb243505362a2852b029a4b9c0da82f18aaa1ce43148619250660943858a3f06321be437e95210dae611423641b590c6482c0da8b910f322b5a0dac2f103690536028814d24160f7c5c892ef16bd0f7e1788b6d25de2e8a178c63b2422486c40886cd0d4e206437a92bf0ba2583c5cd414da416444c31d814d17be2d7c5ec84b7021a470c62f942e829b0bc4ae181b524360534367866118190bc656f814d036b301c572973110a24ae20a6c63b2422486c40886cd10321bd42e886868297466c207828f237227c2028d20b0aaa4a0c51f973b022a466c011828e8013151c29d80091876002429d8c3900a2002429d852b2ede21e43a2883b152d014629d8c3d001315142a3852b001201440a58beb084a0bc20a5c14b036a2fa20a5c14d02950bc64868bae820f2ebc0838b78836b2e440a78476829b191c21282f1175a053c83e837726422aaa0a5c42505e22ddc5d68107829e4b52028c54517da151c62c80090a56191c6488bb0801315142a3852b07be00240288beb17d22a041bf862a80a32f542a3805118aa18f432f8aed226a0a744be405197aa5e94870913480130f7c2a285470a5600245f58d0717d24c240a4847680130f7c29d85471e8615b4295842511be31545bc89db13be197cbb7863d0dca496c43d88792f7634248de90f90292052c0a68f75241e2aac35784b923ba4cf48168107036a3b2c004880100a1237e17890e110722dda222cd6b13910f7e2a38c5918ae0f7c5ea8aef26422cf446f8cab2ab10f7e62b85470a8a2fb462c8b7b0a56344459e844506fa4e74436886707be064c8de9137267a1aac9074d11884a14ac98481490a1a4404438981c9a1330bc1788c2c9a0f2fac5908be91ac22d7a555cb3905e22cea527ca4f1555022e0458634958318f43258ac09a0b0a748a14d01847a4c8c358844c85db1b9c17641f7897a1254252942909ce0fdc08881f699f33a244894cf599d628f2679d219050a325a678c6d90df20b945f74cefada228f2675c0cf2455339e0a7907c800f001c76e4ce5800e3e62670c0071d05335e00393b88d27001c3494455800e115266ac00723d9334e0038dd899a3001ca674055800e0152665c0071c0132fe0038e469967001cbb941bf800e06fa04fc007013d32960038d10962f001c58b4359800e0d622f6c0070bd9328e00394d08eff001c3bf4481800e120264fc00722c9325e0038f629927001c6f34883800e220a645c00721e90c0e0038302919f001c4674a2d800e28b263fc0072f19206e003881a98ef001c9c14bfd800e42323f2c0070fc911b6003846c97df001cb0b4bc5800e42fa5c5c0072ced2d26003905e968f001cb544aff800e5c0256ac0072a692ae60039698950f001cb064a63800e4252523c0072a5d272600389c8946f001ca644083800e020a505c007296d09f6003827c935b001ca61499d800e4e3a4bbc007213d254e00394ca85d3001c174493b800e5412489c0072895242e00393c291fb001c9d54897800e26b2448c0072791215e00393d290ab001c9dd47e7800e2a1a3ecc00727211e6e003901e81d3001c0744777800e42b231ac0070c691b2e00386ca83ef07dc735476b986a355c61b473598122b9c61b8b6f1eba2a5a391d077176111162228b3c8d8f047408d801b00d202ca362c0070e16477a175c8672046419c17546c185820ca235cd123236518b66268aa320de2bba315c65f24ee326a311d1110c37001c49d460ba72e2eaa304c1d5038516c63f38f288b331af437c4597800e1bbc46745958a5a327a2c9c66d1d891426336873489fb39048a244198d9232ca104c26f0411104e7ab8f4a8127024c72743f986e640ea1cbc663219d037627e80dc86b70dc444b43058cfa31da17bc4071bc107d633e81f485e314c487090df0d42109435596b30a110a9e3ec8df2853719143cd42998e0a332a0e7c63d039d093612692e885231bac42b424f805a2672126c60b0c11061635d889082b713140ad418188060a4206ece5b21b901fe09b93e680af2f946ab8be6807f036c20d8dd680174ab496f91cd0a66260a003c62b007e10641e0861b0016016402f8057000e162c03f8bef293a363c14c407f80ae001c2c5800b0c365d9c01f8043008a05848b08f131a1233d40cc8cbe80af01fc003803f1a960124022858300ad01fe01f88e9000d015e67c89b4807f00fcc318006807f60dc01f8f51000d) (q (ReplayFast.packedGroup 6 0x455c1d4832f010a2ccc16083f3188e0db438582690db2553454c823904b2211442c81c518660c046498103194606548598329072607941328ae887e709a41b9954d1a062ba44798d5484d3021459991d9188908561c497c8810b2a640428c4306de0b541a2829f042a311c1348c45071635dc7ca963b0556218c5b8421584720214621836f2a9a197c2de880b17c6491c62240858e0e553404282690c9e311c54c93ef0472460cbb3861d1882164433292470a82185c5f184251865021662282d51aee1a141b782b92a9a4f74436886710e61eac83387d323ca08545b883312c76418495b936305c202141d4421585720dbc83391e515d2218c1f98c46810b085406382a30f4a0212134c36f05722b643e2910104d2302ca589695185230cc25b814f0a22321c212852b245a2f8a134cad90f861c1caa6924717c6108c1348c430c3a31043339619161608f457442698cc22b643e190c716162ba4054826896172b643e291010f8246f43e1842310c6489c5b88e631852156c619814f0a221abca138a9895b34fbc54c4a1faaa214fc7c548f3aa9a0fcc43398110a5623cc8c18881225a451c605904718510fce1b9902321a6445c896914716e20fcc62048f3a29e2a62465c86706e6227e833814f1196453242cc37322d22136aa6871687e7405c61483f3181518de36b85e724f6136437a459d8d9e5f421b3c36f0e0e08e414f8098856b18f4b074255853e2a02126c255070e287c12641fdac9a01240fe424d856a0934591868504aa0e1c3958b612bda59d456c8565053a0d9c5928a8505560dec7c94367849a095415a8b612cea2b6416486d517be1b8c1c38709066e0ce4651832903ca1d1c54242b5849a2f7c5918255070e167415a84b5096e18dc1b39587113e41c4541463785865afc5f0459d860e0e1c39589070a56151c2a0859d17e6561c42697a916490ad6183824d17be1b8c59190df10f621f440c8255070e0ad41b384610b3a26cc2e882c3070e287caf68bfb1392131c01283bb24ea5f3c2e6459d943e2a1215ac2b705690d9e50f8b24856b1c0c6549587153509361268bdf16461b8c86f887b1652301c2b6872b04aa57b42b286530c6e188425b887f0efa21f440c865f070e06a415a814920962d7cb3a88f30d150ad68de8bdf0dc61c0c9df924306ce0da40f082b50592370c5858e63021a29745938cf71d4a26cc2ce885896172c2c6548b62849b2f7c59186e321be21ec5948c0704aa194c31084b7237a0e1c426814924860da415a82c9049a303458586d316c530367318b20980f0954591968f0a5621d2594c2552bda2f82591c255070e2ca212acb91164609541c48b2990822fa2591cbdf0dc6240686f88df90fa2064309c7a31501095612a8bdf0c262ca437190df10fa206452e87a38cbe5aaa309c25513a221042a0836d101a2c8a12acbdf06de1b8c12a82b915ae237c30984b717c215044e88a810f462fa4ac48be491bf0dbc371825515ae1b4c5f287a3950200d49f7890117cd1dbe16485ff907e23b47a983b72bfd072e37286d1056e0df419888df0f4645dc39787170bfe1cb4787887b1102042c3d591bd0fa64d8c17091dd20c208540d981cb0ede558a46fc33106fa1b448e483a90bfe50943e640ef823a03bc46f4bff86ee3374303886710f241025fbc37115552fd632f8a27853e18fc5134b41aede40945554887a07a1d14443408ba516022c05c4adfa6825bd43e14adba22e313a555c1a92bf928fe0c6818b224a4b5c48b4a3990e61f4c437879504b22b6c1d449eb8c921c5a3b5c6e321ce12dc88c4735ac662eaa22cc37f22ee0a7c894445188b2114431a471d8e3a1614004471d80a217a438e87238b0a129c25289650df91c762c288508c5b0df41bf8a6087bf1b6465189f480a3161402842eb873a2702104c39d075d014629588512642151429d8f53194e0144b9a8865092a218c3df82090ed60f7a104c2090e69014642884a7094a259402886fd0d3a387a028c53b0a8e3d0c2a2852b26423d4c65389eb00a22fb459e8647084a0df491a871d186221bc4338553182a1c8c5ea862c80a3151429582eb17aa329c63d90330e2a43f402888670aa6408c88b8c0e85d7329c3df82eb0e3127ae61e8c3717c22cc433286e113b7191c65a497d919e46ca46fd2d728564292428c009020e212e2bd914a841348d464c814f1745041e2a3820918b2082429d85450a8e14ac61d8beb16f21094372810710964c240a497ba909708242a3853b187614ac2a28beb084a2de40048b3b10961254609484b98761b9433592d91aa221f443d8879096a4d543f891bd21f230bc99e92db0a191dae323864117e91cd65c88ad717ca28e45ec440d84ae0ed624a856a841308242bd88c28413002429d85450af6129c252840d04120ed43b58cbd0bd214540fa86bd0dfa4c0c00782831479082620680090a760e7410484950e691036004857b094a129c24a85450a5627ac1da884b197a17a40fa86cd0dfa003c72d840d11be40cc5ef484b876a0904295890d081a2144425490d823e27c40a581390dfa54848058cd6881b10345f643b58c9a20fc1da8b46841332f428a86bd04124b923b5cc3d152e0dfc3b548df8c8e229e87e90e110722d9a206c64716f6313455186cf06fe1c7464c886d02921eac984840d167921468708cac9097) (ReplayFast.packedGroup 6 0x50c417822f0d7a01d41f583ed1d12552421b445596420df402b443786d6058ca0743ed97d62c3c02b435f89f6014437e8143304e129424a84a70b0634b41af851512ca2432028c92b00a1041e0a78bae80a313ec2fd880f0bf21a3cb9a83ed020e4c842f480510ba2095c62c8c51222e21f459d8c4b220e4cdc55043ed8bf6203c2fc868f07da5cd427d849f092a213425384370d3a17ec2fc8d652156397a21bc5f91d7e0e2c34886970d3a17e42fd80750bd2047c441843719ae11541a9818921560eba21bcebf201610dc2cb90c30222062494d83ae886f39b421b8d95011e062242ccc59222e3142426c4fb092a17e42fd85e90b1a2adc4f843ed8bf217a41f684951fe65eba414c5471875203e2fc85fb09f6127c08f804500860064009805900b60d7c47885530882160c2bd8cd713a227844c0880f0a6226f2407c9171c7e0d848f7480b808a38223d2cb7f286d12e6340873a846302b483a91f7055608c4c19827509711e4e2aa84608e8338ac1848e068dbb3c94ad08ef322464e12344c90b21a112ee27d80d089734a0c33c91d688d3043405487fa88c321442c6428f88e60a3a006c55123c21554006444d93da328a12cc64913d655ac12c435f808a3b8219ac90b023908ee87b91e4810b02145d3831d070e48541328c47010a2e9c19a838f16e20c74af68c330e0a0e1c11d8ae9153255345f18425221231041af93bf2aca537c226898d1665113654c831d04762ba416a82b706620fcc61f86db23cd0fce1bd83f286bf09946238085174e0cd41c78b71063a08ec5748a9906be241c61f97db16660dec15b833107e7561450e89e486bf02145d3815102aa09946238335071e2dc418e823b15d25534af68c330e0a2a648848c410cf20e1c295816b06be414c012844d10220fcc8638b3326563a6c88a8c0a889b052428643f386620dec11d8ae9255620521afc085174e054419a835f02920994623838f16e20c74af68c330e0a08ec61493590dd651d425b908f1392203c36d8b3319d230fa19ac265188e02145d3831d2bda30cc1c3823b15d22a6414a82372a9a3dcc62182ab0cc635747c7895d06f6302c59994d92a5a546c9658c2917c614ac0a48a78863b2a64622831d188608ec57482ab06fe0a5419a823b15d2198c1bf8295010a2e9c7c783831aee549a19ac265188e08ec5748085174e0e3c5b88f952ed20e0c599431d988a0dfc1328c4704762ba40428ba7138a1e94432914b0ea22dc461f831d166656140e397bf0f250c7661f858f16e20dfc11d8ae9052a08dc1328c47010a2e9caa689c513920e0c2308d7b18660c7460594b1109a4d644378c41218e3baa132c265188a2a641bf823b15d20a5411b866d010a2e9caa6932d2ae6277443e8b33065e1e5416183832c6a0bf2132ca9904ca21f43ca8085174e27148388c3304762ba4336954d046e0cd461f858f089a56145f1952d16650996132976f18850cd611d8ae9046e02145d389c520e230cc1c3866d0e06553436d9451242e14ac5f19135084a40c4bf6887c85c311a43f8833484cb445c30e8c4084770994599823b06f62a6211dc265166602145d38689188a59d45b8833107e6311c37282b704822344619838704761b343699217187e2f8c4209451084a310c295865f0c1a5eec0c98f0e847709945998085174e1a24622967516e20fcc623823b18822a64ac3861d188508ee1328b33010a2e9c3448c452cea2dc419883f3188e1b9415b824111a230cc381954d137e270c2c88665259a445c25c84bb10fa21ec3d591bd26c60b848ee830d03664e343b38741085a20a411d8a988d130fcc6238265010a2e9caa68d770d122dc494889ff06da446c620468987e6311c13281cb16650fce0429113174d09960428ba7058609041329113070a24944208c4706d22dc46218149055e21e487c965f2a5a30cc5f184250a2209a625a89c884cb2a640428ba7048255344e28c4506fe099462383832cbe490c9488c33029205540a88b710dca55dc41c92c90d9e21f48e38c3f10323d242e885f31366310a132c08524822e9a042c26916e20214623826518860abc3448878810b09a45b882bb04ca310c0428b330db20fcc61480d10dd6043437c832f061a1ec4344d03d1b762a621f9c26916e20aec405868906921f1488086dd0e16021459986d929620fcc37c8cf118160b9461986cb08525f0a405c37115311b761328c4300760fca344c085166605240a7832b18650fce1348b7105760994621808516660d14a58974d1816156c619814f113e10a41a488670f8a4404be085110a561a9436e97d1188909a61348c4704ca310cbb7887d10321e8c54c426984ca310c0428b33112e09a499084d301a109a61328c43010a2ccc1348c4506724c8439c80d10c32104a134c73f15d20994621829d0cc602145998897058255341b9966d0d12174419c964501a200ec26a84d7263a0ca4b38888484cb09a41b983f3188e1e94339954d04ca5a2c61988cb0e2d099613280851666202c5b8884598c64ca499085f927b1202e614826906e609940428b33060e04340778eba84cb09a41f98c470f4a09945b8963b1531099613483f3188e09943d2c9c50d9e1d4461f46178282221458142658c2e2ba41b682692a9a1c5c437886710e61e5486390670fa6099454c461787e6218c6234265852a)))) (q (q (ReplayFast.packedGroup 6 0x140af8e1500f237040498e37008e38ac00c805f013a0b541798e29079e094c221809a813b51ec002cdc106da012472580471c56011470380171bea0274714800501c6255c0ef90751cae16ec2e6891f06fa28ca071c01900be0f4c6fa80451c0e0b5449a876d0fc6011c715809d1c5204840168e250092392c02e83210b3616b472b82130b7610144ad85df0c2a1a14bbf40059b8200b4712800505aa038a002c0451c0e011c715809d1c5200144ab40e38092392c7228401008a381c09089350ece1dc43ef880901c6393426584f681c7012472583b108020114703812101be024c71b80471c561f24221925508ca0f8c1f287b51cad027612990ec800b0114703801700ba166c0028780805b005c02e809d0f02016c02e802d1c8a41740238e2b013a01147038dc104a643b43ac402d808e38ac106802d008a381c09180491c960c8420080e31b82396412990270e9e43b4224875d1bea3944a47816b1c29038e0718df5013a51ea071c0451c0e0124725805b00b2017402f8dfd088623fa04ec0491c960114703805b00b2017402f809d1bea038c72c8125a0ba37f422188ff1c89038e16a80451c0e02746fa89350eda1f6c01581230092392c0238e2b0032353c72b80e31c524e0472281250b360f1a092c0171325038e16a80451c0e02746fa89350eda1e1c01581230092392c0238e2b00b60174190820d03662b1c0e691531b82166c20095371c89027616a80451c0e048c0498e370092392c0238e2b0032017c1798e29024a038c6e08253158e1e0c3c284010ebe3914a74809c81c701140d180e2824b068c0228e5901c7059c7044093808e011470387410ea622b404987751be9024e4798dc100521d4c0248e4b0032017c4868e250126038c20284011cae39141e7938129c2110c714859b006207b2071c753008e01147158e07024a203c07183a11c2a05a471e490d80b605d471e8e55073e18542c1918891e705cc0bf88f31c49241e1cf861491e70e8471e48ad85aa005c02e947b1bea0b6c3c0c1db1c511d66a3d8df48ea7012472580451c0e132c726805f00b613245a58e5483db011c71581b3008a381c02c805d0e8222b46fa947b05aa528c3c087850eb21d7c0f6875304c20ac430a48ad85b61dd63ba810e8f6b132c3da480f84220c2465847b58de63932002c25305ba0012391d46b0cea519a30ac1291e2a22b430a8fa722aa032c3918d6f036201c446546159f4e04a478a815f1cde1ed430a8f9f115a3abcc318fa1080632523dac129101e3c5230ac1291e2a203c0948f150f6a04a478a86151c66057c73781291e2a22b475781210e4603e43b6876101b2103c239953929f123c6a6692d72186135c65248d1815a1412465c47b1035203e4568eaf01c6037c4078eee8fc34dec3f048ad826e1c8c9f3480f82be39ba3dac1611bb91c8e7d3858302523c522d5c47324d904a60d1812912364704aa08fa682533e9c0d487231f42203c26484df09c63e7c4568e6f00561ed42018041025216ac48747b5818602fc6ee94771c6516ae39187b51f1a394c10f8dd51f5216ac37c47b5901e137c3da8d6f24920c6c18a8f6f0426334c7d448ad9ade229e96b884d994a430a407c7b5034635bca66811700e2203c23d954128ee22b440d480f8e463e8442694cd0f6a045c09c8e6f023a0c8471980bf1f360c8c72981a9101d213620384031f3a3e7c1d9937c901f00ac09491b08f6b03b477781951c6611ec0768eef032a38cc00d94ea8e473e9ca5f878d1dde006c0ca94ed1c6504a66b78131025e048c0948fa11f1a3abc73792d701ca533418a898b09ae1b2a2cbcc350a62312a27ac8830c9a53da21bc1a323590fb60f58295046e1ed21f5c64d00621b5c24f811f1a6217fc4b0927286bf245c1aa8f20860730f459e837d1931014612b858309f6014437e82570286228435d8d45094a125425389651a5a14540a542578606095c2a68495059a13ec02888a10d76351437e86d9094a129c4b2835f0c8e0fac29888a687d725941e8cb3103962dba1afc05106061534c148c3b0606129c24a8051093e13ecc1486fd11421aec36c82cd04ae15ec6a284a512ca304c1af930b0272430c08a924b23090d7e212866b08ce1fc443e92d916f10c0e27d805111421aec6a2858d0e46118212bc4a5094e153416684fb00a2228435d8d450dfa0cbc36c982904ae5cd44b28c59187a2cf45bd8c4d0a620adc5188aa2859b5cd424f8bed09f6014445086bb1a8a1b6435e86fd3052095cb9a849f023e0d7c24a83eb304e1294253896510a2118416684e906060e7405b91b286072594c138677060642ac1e895f507da4ddc675818887db467c70483ed02aa0e621f6c3991e9e054472e43d1851e007c01280b31c390c0e11281f505160a3c00f94e6859b04e418183d1022a492ca6a82cd00360fb4059836b07e30e7468f828a87d713ec02888a10d76351437e822f07d604e473543eb80a2228435d84fb09d2591c1af84951a8a1bf424f811f0b2e14541f583f1086e42742538ccb12ca09bc4898e93138110de02888a10d7613ec2749647092a1af437e849f023e08bc25384371d123a4c220836b003a13d22cbc05111421aec27d84e90dfa08bc36c982904ae127c08f83ed201610de2538cf886bf13ec02888a10d76351437e982904ae127c1af80d70db2) (ReplayFast.packedGroup 6 0x23e424f85830e1e011c02188a11cda334c1a181ef071a0ac430a87d7000a098c058401580b6016400a83872e925a441a5401993a205c44204017802e016c02c91f90032010c02280170a2e602200cc0170292016c02c805d00be47bc00c80450086602200cc00b0e56011c2bd874f003227f450986e125925eec50d84250a92261200cc00b0e5615ec2b380470e9e21d474c81a9061e19942ba848d1406461c4c440178212059480640138dc65872005c059008e017400589e93002079c16980130f92005c15880190706207c51d8a2f128e23dc46081eb06fe0a547b4401985a6004c00b87c93002017402c82b10fae28bc4a3892311ee1ba419882b70cd20fb4460401787220722009c1e705a6016400a8013002e0064021805d05660a1c431920b0fae23dc3ed89a8850f016402e82b3050e28ec45688c4850f016402e82b33002011c02183db145e251c4b888c10c9208e46dd87c3218e3bac47b8681050e482ca0588570d6e28121edc615053e22aa131c26311ed0b4ebc782d3093e125400a8013003211040ae914b0af6127c3858059002a3dcc8a58ce106aa160c2bf86971aca1bf45c982e885ef14ec1f242d3808601148a5827b8b0638220f4c5311301079e495805900be482c92384ac8213010c0228a3c814f5fd47ff403980b2017c4e8976724ce374c256400b80b60164021805f000a27a4385800b0a5600e425884ab0ce6194429f84530a92115c31a82350e72029c4cd80a911ce444c0d887b50e81029ec00805900be12c441f880b0e0a27844e98997139a4a3433384290c82441201cc00b00b6012400a8019008652c44f38039091a152cc0284c70c9e5be438586d5264a31bc7b9895328c100e6024804313ce52c433f800b30021c2c02c80150032017c25993b108a6115c22e9805098e18d401c870b002a005c47686d70e760d742cc85b712a60b9c169403980b2017c259844300ba17f44ec9805136a010c0028049008a169c01480bd29f21d7c4e98049008e01146be85a91f06216c17b85d92a85002e02c80490086017c38f80392962279c00584b3014e286c51d89f701a2241446a40a780b60164021804500ba017cb48827a80170124021803913ce52c438f848d13a2010c00280451322286c4fb8a090016210c7689137032e459a01cc71f3002010c002805b00b201240238039008a233447089af111628cc05480a5014e23ec43181b1129e06a40588ea11e6207a40f3810902160f6a470c05900be274425848cd80b2017c255924714351c7e021800500b60164022805d00be233438f94b1131e12c44cf8f73015223ac1c8827b836209ea38fd801119a284c0218005009201144f7871f133e0f8476480a9021a23ac431893e8e3f233438880490086279c78980490086279c33f89ef3002284c02380150026011446a871f01a2403450b873b08de1a5c48e8ce102b9233647089b50e22010c02d8045131e241446648e18e221324c008043000a012402289d3300a235448289e7132e0f840548ec911c2218c49b48d58092011468e48cda7ce602240fc05900ba207a456c29f0c29223e47d8a3303d6253a42dc049008e01148008f83099616a242bc8571332256400a8013008a24c484c810d28160574a10899a90af012402285552a7d207e15887d68f930e3c3e447d7911e18520e4c1c90fae2ae2407c53119cd202e2c7859114411f8e11b8ef48fbf2eac49681eb11a91f6e05480048f930b244a847b5802a004c8f847878092011479e467b8cf6173a3c0d179108e26ca3bacd0d14651d761f08a328eb30124022953e8ea705240ac88f48d830ce4360474f8ace44542b247418086202a390c66b169d0c6618c890b249108c63428d21264a1cec25d80d1007608c472f4663897a1c3447645eb831a17ac0c8463d90861c14212823721a9185e77b8af08bbf0dcc31d90e50e2e1a9c76391e48b5b1b6471386ca8a4b00747138a551911139e11c83791ce20d1a224c63d1d8e52ca1f2c5512eb214921f1c67314c50f7e0a1834287a715748a542e18cd602a417043cf92a61be21e3d2d7031d0ede90693a70de90d3e3e99334862b18f4331829d103d0c4e297814f04b1094e214825284b341ec44f88671ec1094e1b9814f113e219c7b097d10f8a1a944d840eb8db2490c7428383066e1c3c1ef833907064ca43878ca501d64c7419b86d90592490c81c8621048e328ca888329076e3c6c442420d829e1fb48c8834e83ff40f4b8c40839e564a7c77c40678106019a045c08b193e02ca0f6c8cd0e41077e18a84e6839b02b467841b3872607fa092c6d90e163dcc8a5839506720b0463193210bf2215c3bb83290c2e1412071c4251689027614a825881374d8c3d595fa81270a5411b8258805b03b49534005812600b40028e3d008a38248d9835512bd00b601680939caa160c474402d808a381c7128123068a001471e80931c6e016c02c805d00be331c7048a3d2366069c0d491ef02d214746fa802b005a0d0c36c82e50d9500b60498e370092392c0238e2b008a381c66383210626254c66986f11cae393410984cb2ca100160168e25000a05cc6fa80451c0e0124725805b00b2017402f812480f32afc30a4005800a51ec6e0802d1c4a00140bb8e5101363914224815f1c2a01e40498e37008e38ac16a82f310b638a204dc02d1c4a)) (q (ReplayFast.packedGroup 6 0xe1c1c18c3b16622a5c14a91c9036a2dba45ec29d115d1ca68e38f3b18ea3b42306c25715ce0e0c5988a970bca21945b782b706620fcc33d8c348bcb095c2e4cae7152e0f4614a88ae84af0f449488b6f0bca30e412b91130daa30f490b88390cbe2f8443e881913aa2a5a12bc5c904ad179612b88bb0b9328d461d4257a22630f41e8929116de09042e48085122230ec12b8c350c821b3cabb45c9835220e42b8887f0c1a2cc43be832f0586490c4eb82fd029205540af95090336309c1848445036e3c2a1e8ca97070e30ec1c18b310da20f441b6864913fe30dc88d8c3d0d020e3439d43d1870e30ec1c18b310da22a5c5b7833107a230f49f883911ee630e226ac6d113b506d61be86d1152e192488d81b5186d074651a84d5186a06d461b911710f21d140e88b3120862a5a0e8d11710fa206454b8c630ba217cc4d98c38836b2a5c1bf84d5186a1b5c388951d0bce2b9c33681d1052a45d45d281a90e1e0b2418e85c9184e1b8cab9874713ba2cc40f2832f2c8a0ca447881b48b9313ec02886fb2c8a30e4197955916611356388872f10ce408c46042578e22095c185c8b51749095e1e886d916de1b94388870f04822a5c1bf85c920e65a9c43d887911021a9435391bd0ff21d143e9830b25fa30dc12b8c27021a457c26885bb07c233046048c39148e125445e425786fe1c4426a832f04ae0eb414f8c390cee014441f8451238d095e38881a303520c7412b84fb18721bec2e88cc089ab33348fa83ab18720c740d18256861719f4af0872903ca2724185915f065e309c26a8e8c8b93196c32f86650cd630e461b8c09136e5ac42f289770b91230645a932d10722e9488b8d96917b22f461d48b5987622d466e8867208221e481e88bfa29e2a5a45ed1c7257a2f8245ac373187522be15586148f3718a431080cf0f351dd609d8774915b071436f48ab870a41d2451c57d0e3916b60749660800b00142d64525800a1492075c00501d5118600284608f2700143c94445800a11120fbc00503ed0026002800890a30014428471d800a1c72450c0051ae900fe002803e9127001475f488f800a44ba446c0051e69222e0028f0c90b700147934857800a381227ec00509f9213e002970e903f001457d480b800a2952031c00500c51f7e0028ac486b300141ac478b800a1e2a3edc0051a1d10660028418854f001415347d7800a34f2347c0050d1d16be00285ae8f93001472447b5800a24ca3c3c00514190616002818488ff001423f4775800a32ba3aec005127900de00280368eb300144464753800a22fa3a8c0051b291d3e00290c08e830014857471f800a2da2345c005210d19fe002907e8cf700143a84605800a2d222fec0052e351766002901c8b6f0014a8845a9800a406a146c0050519169e0028f9685130014144457b800a3dd2259c0051ed912c60028f6687cb00147a4415b800a056a1edc0051e0d0d2e0028f048687001474b42e1800a39aa101c00504050b4e0028daa856300146d44287800a369a13dc0051b41098e0028d7a83df00146bc41e9800a35aa0f3c0051acd072600289648213001447240e3800a213a058c0051ab1029e0028d4880eb001481a405f800a34da02ec0052155009e002802680b7001403a405985861b64385805b00b2452c5fe8777196d016e3398651093e1a7c246841d0946001416186d90e16452c4e48ebf0eee35ec2b14059800a127c8a589c91af6452c2468562809351d4286842517bd011e15d84e6808b39846024043ae0e2b6a00bc6392f31001602389b5002e0014021804504f6010c00b800500920114275858b2789011e00b80050086011413d8005008601149e280170b16012402280a7200d00e64e8817d1081005e02d93e7000a1d0200ac1a922e9002e6d98f3e800b002c00a8005002e14ac02c805f2d1e274432b84b2802b005c002800b02b23c4a005c95f00ba002c002814900b20124023805f002a460c44080390962445c33d8a2f17ea22f201cc0190071017600b852b2fb600e6005814907f2012446292a117ea460c51d8881222e1dd2002c0170a56001401c800500ba1d644da405d802e0524005805d02b202c424a848b0212282451d80e3132102c602e81590292265c00591f310fa2064058800b0cd6181421484231306127c502868b053e22d2058c00b23e621e487c944728020b84501919311cd017600586e30292017405881c912ea26bcb6f8879207a4a8446241c98ea6002a058c00500ba13240a4800b0e56012402380431ba654ec9048a87183a1b241cd9019008e3df444783f90fbd017602d805900ba017c8f74015a63e4a8444940058afe005c2958149002a05642a6854f01625d24929800512c6245445788c913e50016005857f002e00540ac854f0292153405897490a56494c0e480450b061cac021800515a507264ac8909114623244d2400580161cac0248043008a46cc002924f0732065c80b8ec907c2274a058c57f0b06002c39580490086011405891b3000a493c1cd8399032e405c76481c907f2600c4ac41c98eba26ba058c96307f227da00ac01700b6016402e805f23de02c42c1852b002a2784084c1e9137902c600b852b0b06017402d805f00b247bc00a8043008a02c41c1938513c20dfc45540b180ba016c02f805923de002c395848b0ad615fc3c38049008a) (q (ReplayFast.packedGroup 6 0x2fb41618297172104be0978bed04ae444c5c84257825e2fb45908be906162f9c54093ef04721f0c33d96cf29622f9400a8bd92ade1ada097cb2117d2096c5af81cb17d622ec5af8b9104ae04bc5f2882b1501096e1858be717d219dc16680850352445c43c887f207a1df4224825b17211126948912b06da0524534819d0526028c7c0430b86162fa21a6c29100290c2e30e8d0d17d6537c41f8be50b1e1b3c1858bed22960d34bc782cd241600545ef8bd90852112459086d908db15fc65e444988922e44432829116bd11260a782b906ee5174a23434d86162fb48a5861d17d63434a6f883f17ca11245c8846b164219044bf93dd069a2a02235cd0d0bd21b6465e86f709b24eb4835834121411126042830b17da18745f58d0d29be20fc5f286cf22262b5c0d4912715010c2e540861d17d61124042830b0f422b5c68694df107e2f94320851503ca11ac5ef8ee317b255cc3188b210fca0052235c6e30e8d112618587a115ae14540f282cd17be1b8c3a38a80888f408c8a3430b8c3a2fac6868b5f29be20fc5f286cf15021b949789176852f0a5c43c911717ce111c5f4825706162f9214bd03d0e8a0a5a1cbc12f15020d9e32f8780825f04bc5f386e106ce24045f44367950204bc12b839717d621041b68be506ce2f9c33285d1047211243e38b5e8893318c6478b20872f0dcc02b412f872e2f940978be90c3a2fac185ca290c8222cc1858b5e825f0e5c5f285db0c7217742e8812f15ae4e5c5af88df055d04be14e823d0cbe25ec4bf8a8106e20d6c9ba83ad0752164c061807b025e4de21cbc5d104ae1b5c5f4844917d6194c918910f29be4e5c2e68ad703ca0e5c3a588530c25112612b8be9088f28ac54043678daa1b6459086cd04ae2f945f58455197619045af889506171e8456b425784ae21e488b8be70dae251212bd03d0e8a095c5f58297a29e2a0212bc2571642096e9f78a8084af18745f3911710f240f487c86532726150429580152d3a1acc96341d9af2600520e8ce8d153902762fb81d9270d005611d809d187a005418541b383520eac30387cc813b08ec04e8015071604a411d8c3b002a2e940e88c39152e0a7c12b86a70d9e30d40d98b6f1b761ef427387c3038a471c40c868d271106ce0e8823b187602740948015174a30e42ef8ae7152e00ec36c870b05820ce437d83930e7e06cc19285d119ca30dc0f28c270cba208c2df425783a208ec61d809d025200545d28c390bbe2b9c54b803b0db258ec5b783390df606cc2e89843186d074636c8129047630ec00a8ba50cf630d43678a972c762dbc49c8863024904a600a8ba504b62dbc0e88c390476095c61e809d152e0e2c14f86d9128212ec0948ccf0df1096e12b8c3d03a230e454b825b10c62b9a12dc29f04c222ba12bc23b1876074461c8015174a197c5a78a9683a307444338a97047630ec04e836d052e606a0e8c257187a2a5c11d8c3b013a0db400a8ba520ce559c0e88b6e84af2a5c11d8447187508ee00a8ba5047630f404e838916622a5c9f791831102445c61b861d187208ec61e801517ea2e9211dd2470daa027400a8ba517c208ec90585471812494cb658423186a30e454b866106ce0e24598423b810a08ec4318b6f002a2e9404e838916625edc54b423b802a2e9436a809d15ce2a5c1c4924716622f846478449186a19ec61c414d884602a4337823d0e0e0a54325932b04761e74358902c813b053461d809d209d053612b825b152e05345b7844703a230f2223c14d16de192400a8ba504720dcc383886324162b9c60482950cde02a4995823b0f3a127c35386b10e8a1e448168be1281a28920a6c015174a08e43838dbb0f861f048de8051093e309c5f08297186a163c5148c3d24163024960906d03ca199c0a64297802a2e9433d8495187a1c84604425b987200545d28a97053e28ac61e88af053e095c00a8ba506e61a0439d83931f2a566c5b782791282068c36e4257952e095c61c8015174a1c44223825b052d111e00a8ba506e61c443978c350cf60a5a12bc015174a095c3e6903d0e8a22fa12bc257053e2a5a14bc8b51879095e00a8ba5010a0dccb3c41b586e6221a0a6c515186d027600a8ba5013a30f40a681b51876150c5f08a970b7a23020dac52b002a2e9438e846b0b0e2dbc99081b516610536295809d187a053461c88750109053604e8c3d002a2e9442088b4813b14ac04e814d187600545d2837304ae19ec61a8d15152e096e0a68c3b0cf630d4367914b002a2e944dd834d2c762cc45b78897108a134c9904257802a2e941b98c390f32326c573886710c6419c5b78dbb152d053600a8ba51082321461c8a970c320a7c1b88231199e3e5204ec8290a5600545d2871d0afa452c913846d18710056306801510821792049c6d9002a183412b97c90b9101664479826802b095c5738a97046e30ec14b801500b22cc43688381118a027202cc49f17c2014454b82c3184e192412b8ae7046e183414a837f1b0a016461e86e3029a28e4817887d1076111c12d40598c1a095c573920b18125694b4440159876183412b8ae7010a024c00a8059238e478a00ac25715ce021400a8c3c81272cc44628c3b07021b4412b809315cd23160e281c7006230d214bcc3b04ae2b9c54b8c39052e1834bcb48c1908230e2306c25715ce183461e866d06da) (ReplayFast.packedGroup 6 0x1cec39c870b08860fb4b6597c90c9e0c2c0b88413119e38221f6d59b09510e5e39c85630a8e5b2c9298bb701a208c4bb686f4869b0a6c34084432d16502c5d9834d1772488477f434d8d025a2ca058bb303524cec6c6430d85361a0436a86d7061a5a2ca058bb9176a4c3c5d9430d8daa1b3414d8ba32b362ebc14ec443238e191c38a88710e9244c418e429b8b221a04431829b053a1b3436c86d5063a502c094c30d243604a2186cb5b163a0a445e0429d973613242dc83b70e160cd41f08ec9021a2d5214dc863069a0a6c5cd86d90ada1324221829d0dee1bd452192590a090a6e221856d061a132434087390b722f4414d83e12a8e0e2c7e3434d88863bfa14dcba10c8e14cc14d430d89921a0439c8563244212a2185c64f00ad0b360ca847b1c850a762e885e910d62eaa14dc1a90e222f4443442978a5e1c4a13dc685053e22ba136c39b1e55096e0d4859484af143421280b484ab08648f54215a262418c3f641ff831a063c09e93e680231af4b05801083d7290c9f341a78db2328a0d2c233001d068668288ae816b004c10a81a100ea2fac009804917da197c423839720462e4483980b48343004c024861317d902ae0098049072e2fb203ac01300922fb432f863b052e2e4403a8b2127360df4368886f10ce2064811907316be02ac56b8241071a45c488d8be68157004c03a8b212736219c8118049265a2fb203ac04917da0a5c5c880130d0a01d45af8383252207aa03ac04917da0a5c5c8801303fe01d45ef810d04c20abc43f877d10f61fe437283070cbe4c24b2f8149002a545c9af8b45034212dc8a881a5034e10a421680ab09a21d94201880280eb01245f68297172207fc1208013055e21e487c830705861c444b392e107064c2400a814902a2055423b896b238e01245f682c30026111427d89c9096a1444210842917b2154c03a84eb17ce0f642e0885d03ca174c0e181d717c907fe009804915ae0a741838685073a3b9a024c01300ce03440248beb264a0cbc5ef81ff172209544318b5f0dd6043415d830d0f6240f46dd8a8084ab004c10ac68503d507fe342911303d70954457404980261a140248085241607fc5c8911303d507fe0338049010a482c5ec80130c7603441a28253002a1544913974d15ae4c849978b208093004c0248b91150201860d48bf708b21f3435381fe8093085402481a9002618ec0308b211392095c9ca8ad684af4c5c1c8827a80c3004c0338bdf273621bc4368873230246f43e98e632ee22d7c56b838f13fe0184b5b8be703ca435c5ec40498352019c5ef856d002618ec3888015238e085438d886d10ce21cc8de91370fa60124bb8814915ae44ac9208c0d16bd08561bf8a8083b3155439c86192f09019e033846503b2021400986852b3607ae56b829d273e1852033c1d900ce02120ecc0130ada04be34294b1095102d6b3a8b5e80af033c3bf401380ae02d40098ad717d207645908865172252cc8c18873025e2fac15c867b0daa2f9414d8a80825f0dbc397812e83b302d402b81d900260c2c5f48865024902d61858be716be1ba40098ad703b22fa402b86730cd208545ec824b17be3dccb4583950152096c5f38ad716be07ac2a591c71f0a02d4728424b83d6240c1f08835106e1fcc3a5826c842b0c2c5f38b5f0dd2004c56b81d9010a015c3348be929622f7c0d4810d042a2e44125825717d6096e327932716420adc19883ed1501095ea58871104ae5a5446c872884af3aec63a8f2484970c2c5f4805729622f7c5af810d17ce004c56b81eb06da21045f5837d164203bc44e8ea6842b004c02b8be9068a092a0eccbe900ae004c56b81d917225cd45ef920b17b25e3c6c1801483b3015c5f4973517be0c2c5f3801315ae19a44328b5f03d62a044b6879f21b2240c033d20b17b1015e1858be700262b5c3348be917da1b840338beb052e1cb45c8887b0e1e46f402b8b2108aa33ec3b78b5e80af2fb40338beb052e2e441618a8106162fb40338beb052e2e443878be906fe17fc02b41b387061a2a033cbe900262b5c5f6830b17ce1b84420836d0c9e019c5ef8413065e3664540406789920932009c06703662fac12b81b317d6004c5908be90cf6444c36a8be51722323c54041b380262c840338bdf06162f9c5f4837d0da207645af8215150219240d98bed0cca1e920d9c67703662e441c88f7283670cc41be892717da502c0d98084842b004c59081d916be1b440338bdf06162f9c2c8834c83b3004c59086d106fa0c2c5f3806717be1b9c4318bed0cca31e4a1b401383b22e4410a8beb052e2fb443181d9172208545f5829717da004c38686d900ce2f7c1858be716be0cd4b4a8bd9076e0434a0f421580261b6410a8be884af09345f642158a825b2a0ecd65f00270764009924117d9004e0ec824100ce2f7c00a830b17ce2fa4126879710f2490c87c8149288e004c21491c7092a2f620ecc067172208545f681d9049a2faa10ac6d917d2095c10a8bea84af00541858be700ce2f7c2c88be906e6218c5af89730d9e04be33d8be480cf2fa409782cd23b22fac12b8015238e019c5c881d917da19ec63d8c9080cf2fa416691d917d6021438789c9096a130425f806722262fb2033cbe90cee0c2c5f386e1286a445c36790fb10422f945ec81490c9a019c2db4257a3b22fac36c96cf17de))))) (q (q (q (ReplayFast.packedGroup 6 0x5846f14135883604d477980011d7636240cc83c31fa904d6c31813484ab045406c813d23f23f5210bc5811fa908460b08ef2836f16ac7e2411580023aec7928115026b3f540009541270904560c98ef281cb216cb5184ed191612fc29281e881ab046499090c2812b1bc463b86888083106c79140019faa00042c1807e8003000407281151de63ebc79280410ada03547e5856f1fa2025400080bf299a39cc0c3947708be0c841d28f951bb63f5c10f91ea822b3c9402080d51f9615bc7e8856d0002362453291230a2e20c42b185651cbe0c8c23c889b10c64c1434d835881ab01042b68001027652fc06a8cb90f1a234c078801b022a3ebc7928187224a218c2b283a5253257c47ca40d5a97e568a020c00101ca01047e380011bda01047e381351f960a3c7928001017e0c84a6680d4826b01047e394bf1de610440008f25032a1e342168e3c80833c9402094bf1de604547d781950f1a38f47df801b142a04c61d28614822b00040724041800253347e584031e4a010400080bf01aa03969688fbe81ab39cc06a8fca81c33ebc10b811481ab3c940158faf074a3e5409891b11f5e084410b8f791eb206dca5d8fbe80033c9405f84c909b6138c7e58fc70262010420180e51ce600ac06a8faf0002378c070890f09e620041999488822b0cb47ac40e19f96100c0208f25026236242b6856f1fa2397c21a80e11c7a110c22b94f91f8a1d7c3ea83b081c33ebc739802b1f96376c7eb821f15f9000606a80e509b63f2c2718fc71e4a02fc000856f28ee3f4471e816f032a3bca000cfaf1ce63f2c2018f250262132400040d581aa045477940d581aa039473984db1f96138c7e38403099252aa06acd89119e1b6409a813901ca39cc26d8fcb09c63f1c20180411e4a02fc2b780d51fa21d4c22f816f1fae3bcc07082550c2a0874bad4255827203543a98fd71ce6373412a8f58826b03940c38115abd23efa05fc0c3017e378ca3b8e3c81cb04d407284df1b12213408a428f87664df204ac4070816100c1d98fc51fae3f1c7ea8457012a11cc1478ddb2d8a12a2014cfc50b8e00f47eb8fc50996049c20284e109a63e54202802905f210ec2dc85bb0baa11947bc8afd293602f471e44d3880a00a4062821d15f91006004858c865b3ebc108821f1ef20cb47eb43c3919638f213ec67704fa1a7a1d9c403080e3f1c1d98fc487630ec420083c2898b1a3c2e144c183725f3223bc53118a1116e314888288ab106c2c58144837b116c20a80d50e4613d4a3540fd876611d49de94e30b8a06f48058634800300ac27991d310022014000876922a60ccc07e444988364e2a159d1a5056509de13b953c886b332c7c8956108f6117430d442d8046529a210c9c9194a0e62209d253153508562968214870b1314013438184720dc4b5c43778852053c8bd86af0d461aa4358960084d31f2c5fb409b8b36141c186809b17622cf41bb864105721b4c0a7926881372cf4134838516f6141c0e78c5915460e040e386d301350e1628381cf18b22a8c1c28c570826174c62989ff2ada2bba209cc5915460e0458443859546141c0e78c590702123460a8429061e2bbc11b8700861f31fc4fc8241225619dc1c6843502a25b84013430d84763162134c59b05be09a45f643038f9e2aaa134cb3d0da6141c55181cf18b2071c1c08531259e21bc43687950f5656149b18aef16f644ac0a4830284770b7c0e7c265287209940e7823b061a315c48880850d5a4404134922508250c361c2904f264e0c3c4444265839e099445d8c57167208ec36a8911010a372c3569101070e485c54f80b506f648942b884b50fce2dda132c1cf070e21041c38b39153e3484889904f15d60aac97390751cbe2ddc624832f056e0fca0e7c1cf046b444c0d041cf839e099411a8a9b189a2cd4ac38b732cea09ec54d4235870e41d20e7c8ab0476099416183851536313414f865f12220214186814906d208d40e78413aa5a02d2186c085061a14ac4e484b511b50c3604283850e4e195c05a86ad061a440412b426584ca244404241a18d0a06821a6cd4306990996342826522260682132c265154609ecb3a824104ca2a8c14f86390b361a143848b7b0826605c59e86d306f6071c19882b726c63d6c3d6860f10324124b938c1512422fb2209c241047615b41c282c306d254b40a480b5061a1d3412b42658476099420996910169104e2b683ed861a21d2132c91104c90e5e25e96e300090d3658284ac863b15f41a6400d801a52c45d186810e7200342ae8015001a482c12d8084861b14b4042429d8932202a14dc4990e9d04a64498071103d0036340800d28165a2c14d8bab03ea1cec39c8863025214542f48d0d04ea1a7c12f840f00b611ac2828b050df904a622184a8801b218c34087390e760a6c5d581f5053a566c38581290dae3b6c2f3927b24ca0cd414186f5001a160470441298e720c3414e831d0d9a1b645d181290b1e1abc3008bcd0b2e2e74a178bbc863b499434784430e160cd493287390afe32f425680cf063a38221a6c57910a10c7632c8b8a861b1ce414e84430daa187493284ad0afe1be4ba48b04853b110c14e8baf0c3a12a214ec5630c6e1c44755829c85370d341868397063a0a6cacd8ba2863b0c742999131103a487400a4397975e0c3634085b905360c341a683971a42) (ReplayFast.packedGroup 6 0x13bc2e887ef19fe0fbc62540ff8a5627440588051185e3144bc7849518b2304c33283e101c7127c05a84230a56274402893ff185d02c6295849f016a14c400a80b10806129425380ff023e038c0c28b9308c21d4428d851d19ae06dc0c440e380a203fc058942b093e02d429880152f1e14ac24a8109094a129c405840307f6047c07181350bf61a5c3488cd3040a022c4478461000e149c319828b05d5001e0a981590382001a09ad721072e149c0ac83991fbe3f6c76081811ce9038e25284a7101614ac24f80b50a620054201978f13a2047c4aa869b01c6213c23081350a4e1e240c4413582b2147c02a87bf07163ef2058c4a5094e14ac24f80b50a62005424a8051026a255473086fd0a0615fc0588455076212cc29182112c063d1209ac4a5026a0a9407f849f016a14c400a978f04110a9624a82a5094a127c4aa878b0a061bf2152c49f016a14c400a852b0876014424f80b50a6200542958495094a04d407f867729a659fc1fd811f0bf61a5c22d80b10c6610fc5078461000e53b42f68414826b1a3c2fd956881ff03fc295849f016a14c400a84952f1e274408f84a7094a072409a85fb12aa1a5c34880b10d1e166450793210b1a558415287c902b2103421642a587360eba09ac4a5094e072408f849f00a2318c37e804508aa0ec434d8695013e17aa07fc52b093e02d42988015092a014433b85af094e1294b3f81c907f603fc37e8045054a02c207fc4a5094e19dc4e8811f093e17ec4aa86970e9e02c434793210b1a116c319851f215204d4145842d01fe10d222dc6970cee335c147828d047e0ac2084c5d1093e02d429880150a56129c252845b0a0615fc08484b30806398412880450a4247141148e688807129c084857f007e100a22dc52b093e02d42988015092a014425283fb094e1744bc786fd1726072440583972856116c6188c1518a62dec59e84230cce0f8473187b708cd116e236847508b62dd40e58b3688eb2d9c0e58b2c88b7108c1f0845a88db2db40e58b2e88b7500473d8ec91ff2037c20594e488771bf4022d72100890f0e280811f093e129c1e18d64886b07e413f8cd7087e10f4013442d813e36fc6b24397827e213cb018396882b0624206c8a71c11101637e85f90bf61a3a201c5030e9e609cb9085850a0214843648e61045634b40e184b28763014424a857f08aa0ec4a5c8cf48763014424f85010b0a15fc2538455080606249ad83b11c1e4f12201c4a70a02047c1d883c390161bc464543b18b0a15fc28184a70e9e014424f82e107620ece22a8e1e876311544e8811f007e1a6c34a8ccb013e09441d8818911e24f121d8c16929724694988838a872f5c8429343779cc214a2199c06900d61f7c8e3432d8bea1a3a004c5850b1200220a6c8630aaa155c0a68425065a0ccc5798ad12f0e053c40a91832542295a199c3330aae1554196814d084a2ebc1bb8adf20f20dbc25a8897167d0ddeb7b97868667155c2aa832d029a218c60c8ae3174212dc11e8e1b06e22a4a196c86310ca01e61558078829b218c5ee8bdf15ba02a425b850f25ba21941c7923705562afc71640fd8af20c742be85450a8e14ec00488a301fa19cc2ab8863268e19ec0a680b50ce64d1c5d78c4b0c862bb41bb8c12829b2fe460d8af71782053455640fd91460cb42be8579001214ec2a3831d26423d4c07e432d8a7600542be8547065a154c38e83330dc630ba199c32d0aa615f438e8547185e0ccc29584b724fe483a199c32d0aa615f42bc80090e3a1cac29d85470a8a0c745ef840d2642300c595839715ba1cc4b608332872f14ac5ea8bd11a9a204c5cc4333ab0a2a22196c72b0afa15e4004853b00a215aa190d353220202d490786470d4a1aac979430987162f4401442fba41619cc39c805108da0eda17cc5cf2af2172a153c51300bd061606c986303090a3e26183be84ab191c212880e84a31af437b41298db204a20a6c3710299085e386839684230094292420b84a2185a0c7c353031d033624280cc836f188422d418f86c2215a09ac70d054d03360668480822b0bec2f98e64821f061c926819081fb320c04d8c6c81f3222c37e40e18b321af43ae86f6819311f464b879b141502fe05686f880a7282c06440298052014c79280bf1fa9014e01480011d76014c71e80bd033208446f1405380a6543c23d8fd480a73f54a3b802904aa36246f1818f018a15f421a8f94805300a4000938501fa3f1c20780e100a615b406c84ab088600a471e80011d76095473980df024203e40cc876d1de61d84a7c828e81fb04547e580011d76132c20182551a5239ca070c029000204547e58ebb01fa3f1c265846504aa39cc087938501b2037c090803d0eaa03847e287e10875043e08a8fcb08063f1c07ec4731fa900a60148fd481c31054070402980a603f40148fc681c3082c070814300b500a608a8fcb00023aec2b68d8908f64ddc4658de3082a107401440fd80a615b46c4840f1195014e02981151f96000475d82551ce6037c0908d8923a603e4203840b08060ecc3b38fc51fae3f1c9de877308ea043c18380fd1ef20c247df8faf00ae223c9c24053822a3f2c0008ebb04aa39cc06f8121007a13247ea84cb1f8e03e43b68053293206da029c0011d76095473980df024203e43b88809022a3f2c02984f8822b045410b8134851f)) (q (ReplayFast.packedGroup 6 0x2eb415c8e870cd62a441ba87a91841035629c858d0a0614e4af6858d0e4a0d2c38486d52ece13ec651861f1fca0354b638399067607c218cc319223a05a439243198a725f6c86182fb0a9e5cecb0189a12152382217fd5ed0a725f6c58885392fb62744bb3861f232e0bec1268a610b7a2ce217dc53924590bb6a1f94091cc10b7e29c97db2bda5d2c16f42eb917a2b42174c6650cbe5e9462785e72a3a443a170d7772c922122153c36d10190a96af681ce8523182c568428ba99a0622143c319089a1ecc668427da34e1cc2100c0210036267402f40238236047403780230042080417c40f38d920b2c07985a884e70aec25b814f25f61dec825409f813e0f1a131d64700a2098a137c0cb2a1e48fa131c53b282e411ca0e973b234109562988c90849f1984b55422d801a2b42115c2bb096e1844bc384b72e150886197836d074220ca10ecaeb052a2a7a10cd2d72789084e3ec8190841356cc0fdd12504e607ec9bb420599ae002442a41fb948e4d6a0f7c1652465079e2f7807100da19f493a888d07d207ec01341dfa812480c34f41a78fca069a0dccc7b233906de1b98254831b0b0c89986d90e1e0da49df8633054e1b2a0c0c0290c2a0e8c7a08f090b3e3cba0a6c14d1d51056e1da8564829b38ec794408f88de023a081c84b0a9502f60af8a1904564292043d541010e539c27540b18e1e18141238026806f00dc01cc3410206275a01bc039067e00dc2fd86fc807300dc16186d90e1e00e40f381ef17de1b2c25f87df0e1e055437a8cd70e9e126422040398fbe210401b82c3029a452c01c828701b63a24b2290b506d2349c0584039829a452c17087df108200dc16180bd06724f9c01c8364817b05348a582e1006e0b0c4eb82fd017a03640678063006e53340ad85f32c8a05ac984415b93ea429c0ee81b907e20d8a05ec2c313ae05348a582e1006e1d3cb2293e7017a0d920a6c2e105861b64387815b00b6124c0a6415b85861b643878499029b158c026c2630d9500de16186d90e1e106c01b90a52116051c01f822b00b60b84026849926521bcc36598270b4a42d41b48d1f05160e7439c97df0eee158a072c22504420bf201bc8410282106c16186d90e1e1b2c07488f1006e0904b2f9863248605540b5815b146e335402880e5019e128c8e38222806f1c3c16188f10db203a436580370282106c0a6924302aa057c0b5815902b628dc66a84bf229603941ce84a30bfa27d20adc41b077a141466b83c30ded0536161814108361b64123836103ce053422a8449093e02840c640378282106c36c90b506c6091c2228505094e00dc3a79826829b05042bd8504826b036ca0c412d9cee0b747af412782b61f9a08cc00f0df904262c48462820b1b240ef40ff8c3231a2071cfa31f9a0e7c7da40d5809a28f2063c531002902f60b580628163118401cc03900c5027e01692d70321014e28c854a807305642a54033827e580a017d809169a3f8a015c405001f00ac0078143005e0cec170402f892a003c0a181af0e9e011424f80511a86535429b8c750a2a00c42c4858307f659fc7f78ffb1d9a400c6e885c68057003c0d78128801f129c25281c910a2127c01c800f0d221a5c08f802b013e0622015c4a7094a072424f800f0dde1a4434b84611016125408f805115aa2674015815d01ea001c669402b82b215ac7b98ce121921b12007c4a7094a072401c802b045e003c428802f008a6022017c49f10a21184aa096068057129c25281c908c2214401c8051005e5504a158045304e5c84015811f093e15b40968e7d00663ccc7888f391d3a087406f913d1e5a59fc05e864d045a09f40294033808a4014022849f0ada3c04a3f803303263b3a019ce8b043a031c05e8ff0805f00e425384a50392214401580d5016100ae022849f005600bc0198e7929be343206ac4a7094a0724028942a81632144022900f10a20114058821d0432084c7a685a51ed502c6022885101c604b4230849f00a215b434280b11b8e02f406a95470b72178420584091fd9038e01e8e0281ab21446e3812d0ada18bc17f91b1200902f634294df2cfe18bc2cd8d250bc502c60968f331bee3c44710840b018246c201cc04500a204fc01c84a7094a202c0e4885102320414b01801b0162245a01cc15f093e05cc02880d5027e011408f8685007205dc25381750e9e2e4c37a8f5305d204a435e88b90046006c1ea80b101c62f4405e8eb681c70da4c138241304102f601e8f551f9e3f246ef8fc11c72049c05e824e8163129c24a80b2808b14ac24f80b5016214542f480e30a62005407f86fd0a06140402284a7238903fe05880ff1a1a145408f8051094e129424a81c907ea09bc1dc891281ff02c428a82250a56127c05a80e30a620054bc785e91a1a0144b909827081e129c24a81c907ea466401295910a4e0804aa092af233d038e0588d0d07b214ac4e880ff18b21254609866b01c503fe29589d1016219c42d78c4b0b1e01446178d0d093e5e3c8a582fb002a053436686d916f20a4459d40b18a56274402880b1185e314424f80b5092a304c21183e10cce03fc23387f110fa216207fc49501fe02c429589d100a25e3c8a5857f26021ff207fc52b13a202c46288051185e127c05a80ff002a4d543828425094e129424a81c91016304c5bc8b3b07c2199c87482ed08ce) (q (ReplayFast.packedGroup 6 0x1cc443c903d27de2a6c65484b70029005e1188017053303bc00a84b7244a440447140178462132412682bd0a92195cb4889d10e4e0afc16082c5175a12dc14c89790cbe5c1c3b5887d07b2206400b8bab2cce2b44157901714d50b1625b89d1057e0a6432b872706da15bc16290e710fa206417089792d5655c400b868714d61cd456842e193a22eb2162c9d10cbe2eb2160c2310992093415e84b72d2215244e882bf05320b54371927d104a0b0432f86650cda23745ac82fb189d0b0674c8230857f2a6c0788bca857b152432b80ef2d2227443938a75055e2efa064c0c919e50ab62b28f3e844320cc78b8221074a3e3a132c3d90ba2341493a83811539095e383866104720b82124c2e50b3103be29e854113a2019407784a883eb08e41b887070cc20a7cb55863f1092214c81e87912c921f4c95083472b72108c213842b075a0afc15e875b104d07161ce8a2d073103be2a080ee822f10e4341828c81df5a5407795ed208e045cbed8b1314b62c7c37189d1163e0dd458d40efafb603bc08b8a6081df5a544e883712bda411c08b806503ea0a7c5fa8b3d11de0e240e2839901de09245c48eb518b9092603281a91f1e462c78f41f5822e411c1b895ed03ea2d4463288ef071207145bb839901de3ad20fac371208e09245bb81f511de07120fac117167107161c48b9e822f15040e295ed13a2494c36a8116838b5a5421c8541208e07d40e2868304ca019412b8ab52b12494c63942578872150482381f5038a1a0c13282b904ae2a8a132c2b906de15045fa976f055a21ec0a48527051a12d43298a9b139e1b8c54a423180ca02120e2c1f505720dbc2a090472bda0194b4a81c517ea3414118850914a108c61b782c4838b1a1403282ab160e0e6c1b78f8f04624fdc9f78239065e1f0c83387950f961b7c1d681c50346231ca6681691dd108c655a8a590352217a0fad5ed0d0a0bac13295ed058207d41188a7e858301945e482318aba489a0fac37b0d061504823830310320decaf6868505aa1c2436a823117760b045d590a303ea078c5e781c705fe0cd45ae8399021a3a8a132c65f04ca0dec14f83b113ba17442da42658d06150482395ed14e65c1c43e887b103246f47318a6b076a2eac13285d30825099636a86830a82411caf684390e12278c42e824d07b2195c132828d19661b2c07a834a876b0b549cb85d1214625e466d43b192de26ca160d5ed14fe1974b5542658a821b2480b84390a4e0b2c15883bf078227440a495ed076221e481e8265263e29c2132c5410d9210e429389d1076221e481e887d1032441c0a495ed06f640dc91d8bab0cca2eb42a086c92f020b0421c852105961af48238065053e26cc07889dd0ba2194c13295bd065e1bec9d68f868763445cbb78c4e84e706a413943978a66004a1adc6ed13590c5e38686d90fca11349ef41ab8db224e4092407b853e18fc32f823906b60d9c2de9375280a1f1cac4807b0bba0ea40d583ac855f0db45a040f18cbe289c1cb82af2a5a03c45ca42af88862ea4078c2af062e0e5c19b8685124a0aac994833913ea2c5c075815f01e237a21cbc2a500ca2c645e1831986f62d0218bc31704f60e5c1c5836d06310abe1578b72873f21f440c87a2872f0e5c32f83170706289c5e6439786da0a7c32f93eb0d420dd632f8396855f197c1ba82ae8633197c18c83978e5a0dd643e88192d550c6635086e50dc22dcc4ff88d718f90c5e1b68387153601945a08bf51785095eb8c8da517ed00d636a82d5006a388c90b403581aa019412b831924a6150418b92530a560b5462b93ef2306220488b88b1189e00d42e443738b221d5a18cc25701aa0dec18c8615053e320460093ef0702460c6108881101a00543988541208e1b8c630431984ae0ae41bd829303521cda12bc0d506f62eb414f80290c2a095c5a08bce84af404c36a870924a605f40b882571c12020c1438bc484af573c8fe90da81ab095c92380d5063208c41b98b9684630b541184373845a00341e843198cf62ea206ac37b01a9095e16a834504ae388c90a425784720c642958b8f0a821f148808015029e095a118c29f04f618543408863202620bc1184319847201944e89253171e1f148808319180212a4a58969518c20d364218014863327440328317853e45ac30a42df8ca60b7ca6f8f1a85ff071c8838795266e16cc17dc5d1272e2b42148c9d10a920a4216fc5e70b9a514c86d429180ca21042f9883f1ea602b49d684171f0d09961e582650ad232cc34182b1051109965f7894302ae1762025c04b10f9092666c95668457073c5d841f182ae1474511824883db32cc1a541d98e0a08aa032c1d900ca151cbb386190afe1ce20ecc5472ece186403286d503da27440ec920b24ce5d2cba48709264a31bc20e834d248a0f3c18b82f90776173a08bca9f1892323c5d640d5870e00a2032c0652e925d2c2838711061a43fc40697492e9601942838711061a09945888a71175224ac5d681a12ede561cae6826110fa2d5402582908197032c1f34065802a3b5c0328583223a058c392406580ca14e4b10831903124ddca0e82fb01425cec00d81171c110196ba5853905be0bec17f95ed063203542a7854d03e215fc032433b879e0e62032c9792ede21f440c80652e4901ce039806b095907c612681492cfe33140c8836d05ea) (ReplayFast.packedGroup 6 0xd7c0b1901903ca03a407c8ae115ea13c458040f9855603e454883af052a5fcc75440f98152390a074c2ab15e2305c105951480bb482c889802316ee30b46088aeb0496313a011d113241601e43858679231e4a0c9a3802316ee03a402e85cf07b230b400a8c1115d61bac234405d9b5e0be407e82ab01f2397c5828d4318e2089402e82131ac90be61aa82ab01f208746fc40f98b0206bc0d694d501f103a633c93472226482c03c870b0db20e0c4e4958f26b20be407493ed04cd0e1e27d80010f250e16677887687031ae40414375810631d41f34373870600da1b3c64b0c790d7e1af923706d509761c180288137026c12e4309861202121afc24125150d3620f814700b50d1e37785ac868b1be444786f486671b6444992590df1022604494ec86470e6463f839c853b124c14e42ef85de5c7218fc70d070a001218cc51b0e3d0c561cb80f0801b00341994053801a014a081c00d0205043e006810e861f003492e430d801a1ee2185c00d1c21013e006804e8613003467e4303801a2f4217fc00d1c310bee0068d3285d7003492642e9801a4bd2172c00d17ad0b860068d1885bf0034b8f42d1801a2e1a165c00d238d0b160068abe858300344a642bf801a252215ec00d13bd0ac60068b8c855f00345c242a7801a2e02152c00d18b10a460068aec851300345a1426b801a2b3a134c00d16d509760068bc684b7003462d424d801a2b0a11bc00d071508c60068b0c845700345a94219801a2cfa10ac00d14cd07e6006854a83ef00345b241e9801a2aa20efc00d14f9073e0068c22835700345bc41a1801a312a0bcc00d18a9052e0068c2e820f003459d40f1801a2a82077c00d175d03565828d430955027e05397cb09fa0dac21e843f05a2009a04dc00d2d350246165962c8003000427d8555250652c45f881ad02950006acd839509f652c4633855525065d1c04d972f06460c7c0488057000102462aa94b125065cbc06c97550c4e18a430c973502c605e4048809f156e12b423190bd09ca07a430489a6813f0034941841d081e126c05a8015201a121c23b409b82fa015c014409986be38fa03dc66b09a901e60ac82f680af003461240118ca219dc1208a6308fe1c3c008849f091a110c3ec80790722015c2b3807b06aa026410c818881330d542468567094635cc6e4407b84820da404f8a3d1ea2057c6f88e551daa39fc0148fb929f24d0c4ca4079848219dc531849f091a3d947f24011891a0c3c0088067a64201ca008c83f00f2127c33b8651275a019c36c86ed0de2077c34f95990eea0042033c067007e1d6437b40678ca2218c24f848d0f423af403385610cee1a7c37983b280f30034431849f091a19dc32880730db21f942b38db7201a2e2c04280151e0614bc0834073801a0c22033c6770ca20a2421981bf051e0ac2032c1a9224d012e0fc8d0a809313ec2a6853b04c6564425e9209282e13940fb840f00e613142004043801a304a01dc00d27a100d60068078803300ec37c401790c606aa006c019054a01949238017001a03bc042801500ce08545384017801a005c54a401981de00540068019046200d4a968042806b003401a404381de073c538826b14c100d607781cf14e2085405a40199546003601a800d008601240778065010a005400c91d918ad010e01a800d00920d1407780650e22021400a830d0136010c59e404981de08aa006c01701de073c0068ba30daa0124616867b23b230ac6478b2e809303bc0e78ba3002a019400c8084801b52c407780150e0a073c032808500922e6c36a84292426019c006822d046e0a54337804b162247640d08bac80970dec04c80d4809303bc00a837104720194042924700ce20f48144035802e00d4077801500925e2c07781cf175a2e8c588861d0daa21041488bab015a2ea488b804b0de9012601a8389108203bc00a81cf2f162eb201ac065010a03bc03280352a5a02d41f68014806b00d407781cf06322c4201ac03506e201ec07840358472197c1b8917906ce1e3c2e888ad21b500661b8824c802f1c242648231002e097416a80350c9e01242cd82690ce6077c36a8d2100323dcc12d81c7061611340d48e911db2066470b423b908608ec408425b806a22ec30e8231002e0af412e8049248e1b4c05a8a9d04b629c2134c04905aa026c15e404985aa01241488a9a84b70ae41b9404981aa012211dc64b17561f8c116404985aa0a44626403584ba0b54118801701de012411d825b0db6166c909907515160e1c01a425b857a10942968ac11086204462b87950fd20b548a0844b0c1e196c32e83c121462af4b34837b1159012611882bd04b61b54909804884bb08c400b92470daa0af405a852d04ba0e240d4821501de08ac07781cf2f9208b418a8bac84bb210c40a918301de073c5308b1106e2588a126c89f04d1010e1488034802f08c400b825d057a1324148954b05be093402184af1085097600b88ef0a561324a96824d07121b6c32980ef10820054174825c8533415c39840178462005c26496910532093200bc01704621b8c1538731099203bc43c90f9055e54b41a6824c855f21e487c86d5099203bc52d8b15096e48941268549242e27441578b1a854f1b5411886e309921cc443c90f9057a12dc912824d054e485a15ec0ef0029005e371870301de005c1b782b90d6a)))) (q (q (ReplayFast.packedGroup 6 0xa6443e887b10f222043f888190ff21d143e9872f07563a0454d821b013e110c219849f0caa2a7c07c828d0c560a8433e8535153a205c2eb8cec813f19ac371853b000602d476f84d5084601145308a9f03661b0c15a940104ca29c2015c121005a012429d870d0006149c2918319005201cc0c6809f0b020d4401580e4831b000c014802d024201243868f2b1e760d4402280e591da039454d414d8c8e14cc3a14121805a009455140fb874a1d6430a40ab954a2a3c0898aae805b005401680ab1545039600186cf0e5e235c4338447154d02ae001880d14e202ac54f88d70da2097453040ab8152011400186250642123454640a9810a00b400a803b0006084c43c88b1154500b6054803b01ca02ac042802d01f629b2055c86514da0214016c02d000601e405582130fa620748fa9205065e13bc97f8a6081cb039405c8a6d153e000c64d88730fa6021400181a92bde5dc4525924114c1039601680e50c76324453840e5800629ec1898ab0815300b4054802324162a7c5388253151902a69058a8d005a02a453881b705f102a68898a4b0152082c1c78a6d2e6a00b454a86eb021a092c3fd89c7153902ae40a8873052d01e60018079258900b600a8025805a03940128003035202ac25e855b2dae1f94b75812115a229bc29992bd10e61f4cbb8914b14f504860d480030242181c3e6881d075a44c468283148243000c5228a5d0a664af45ed886714be419cb0d90448157039403980e514e200b444b81210a3a157426184b5004a06a40018a95151a3634055814d072655ec2d38a9d153e0f8432e8e94829b00b4012856d1496177c00b8a9e82430394538802d0e7e292c2ef914b153d00b601281210dfe068c0908a6d01ca00942b6814d072a063425e96ed2dc609bc0da8153005a07bc013935709da1044494830507ed06d625e96eb00060cac85b852b1dbe21cc3e995ef1b1a29720c6c12114da00940018c75152a043475c816302fa5544a21853300e90536012856d0242452cb5b91948243039403986d90242156c012856d24460d12090c6d90ab629b4012870b066a156c0d48ea1021a2a52072c0e501be2982072c0e502130e3c7b980b881cb1b44012800314da06a4af7939d0f9a1d14747867b153d01e643987d32bdd009601280790109037e0ac809383660e0c0c640258126037c3a085510a765e3c17b920b004a4a0cb6a923707fa03945248a4d2292294a072c8bd15222aec2278aa681bf024c5288a7701be0f4c2ef8ab081bf037c0498a77151e039407dc01700e50396528823d15f22ac496181b50f39037e04980c5872a082a049c6812816021200bc865002d02460018028805f0974001c62d00ae0db40018091005e024a048c0390e1e0ce4994931d2642318c478841f012214142bd8155088900be02b836d018a569c02b802f06da0314984815506fe0df41c4800308861c3c01c86d9178a0b0c01d80df088a090421084b501ca05ac0af8167070e3cec17783a32bf2070c840861481cb015c017836d261205541bf837d0712000c221870f00721b645e281490076037c2228f7b03ae2a6c9468867226e142c00a40df8aca403476a816502de05ac1568df11cfe048c98d80df268603ea062c0e90c5a015c1b680368127015c017930902920dfc5368aa300ae000c1c4837f0dca03140498531259103165418a8505f643aa05ec1f900c500be1b68057005e00dc316402f86fa0dfc0178a60807b490407c402f80ae4904074400380ae0df41bf836d0006008c01b8a6080070db402b83890c5a03941be80030e3a091c1c38f3b067249241d19309005e1852001c36d006e00e416186d90e1e06bc08482412522490c5e2815502a205940af8161017a3b4473e82b31bde016c01e81210c2a0ffc0f380c50006420c1078f8481cb0df41bf8a6100ae0db401c80e503fa275a072c05706da039401c814d03fb088419f83da829b015c1b692912612057c01c82c305fa08841ed82291cbd03961b6805700720b0c36c852b07121c3c084814d048e091492187bb1276055419c931d0652024444280e5088a15ac0fe85e703b9091e0a8958a848b015c1238245088a0e24110848b0ad508861c48057012614c403a4109858606bc0d6810926121eec0aa8151143202f43108245004e016c0ee85f507923dda084c70f194a0ce499489b902be05cc92180eb0af6188431993330211053602282ab00ae0db41c59309073a088492596d102990e2e1b683391bd10e26316805706da1a2c0ac818c870f4b8c79d41a78e1a0cdc0d3435f8a5e005217cc49f01690bc60c3845f03150b8e0ac81f881675df405942c5a75a0aa2112cefb2659087e038806909fe224a000c20b09f600042aa8400843b13240868dc4838f071c3ee87ab266e40dc4f282e3043e10248ac4213a1f21d1414b420b89723dcc07441b98db201ca074c2ab01f2185205cc863071e0b24011870b0172555c96e873d01d20db40ac84df11da02140d480350372172207ccd05043902e61c782ab004603e4add82f1296a1ed49a2836d02c6055405c821281f30e3c16482ab004603e4a6c855b06be555c97392dd06da058c105861484273aa4105caf9058a293c297809881f3008c074c38f25ba1cec0ac96ee804708d4011982b00bb0e1cc124023a226482c03c802300ba0e3c164955725ba) (q (ReplayFast.packedGroup 6 0x1d3c00941fb9a1a004a0f7d75d0025079e33d801283cb5e3c00941dbae6a004a0ebcb470025074624f80128397291c00941b590ca004a0d9d4d30025069e34288fc833f20fc00941999ee6004a0c6d1ff0025047e08f801282f3452c009416f8be6004a0b3c69d0025058634d801282ab1a6400941538d2e004a0a6c691002504fe33a8012824f19cc00941258ca2004a091c64d0025044e2fc801282031a1480940ff8946004a079c499002503b6249801281d7123400940e9892a004a072c4a70025034e24e8012818b3ab477681991c61030e08d811d00d24482006c045001902e689580ea813b162c1a2409b8e1a0802047c51f011d01ae035821080730e0c01c408b81e6106203dc0030b3901e60018c9a80b708cc1a6404f887a0a3a01ecdcf22d900b6311808a8047036c67c40138186004c04d817918ae00b401180b9010a372c5bb852f042601e43e683ad007a2ce2016c01318ae030c04d8179175a053c1898085005a2ddcba792b7185a1f04301810d27f500b60098c570136218c9058aeb15be3042009c0c50136141c0bc8003101a2eb4069801300f6013c042802d01ca21e43a2872f2086312459c8655079a02741c183370942016a072c0c5265a445c57589ff189d01ee0bc809b01a6004c001807b0c4a02142458c1081a7110c2988320818b2ddc04d872b02f2000c0e58839101a2ce443c90e1175a0e0c98487450426004c0a881550e5e0214624803907ca17dc1ed409b8136005406980e5185a05e406280850cfe008c59c81cb18ad03160bc800300520e0c59c8e630f5e57ba04dc0d301d20c1c04d80a384c2031204dcbad01a60c1c07480150e1a03940bc8c2d15d61bac001810d0d02502c0428dcb044e2ce436c83350052026c11c8a0112820c443bd829303ca4d2c0cf8ea10292028c0be812501fe0a32074c0e5185a034c183839901d200540728179021a0c1c10e8ec307021c7489196210d8d03a60698307073203940698c2d060e043410e8ec31fca3cac8918569059a3be2072c01501a605e41838263010a03940768b3901d201e2076c179000612f4195871f13920524a858bad256e14ac8c1887325fa2a7a072c1790006315c0e58029039a2ce2069c17901a600545bb87e51672000c0728c5717fe2eb457f86d718921cbc6ab8867189e408c089912d182103963f28b390ab61cfc57580e501722eb2074c52b2dba0e5a072c1792daa14ac4a540d3802a2ddc0698c5710c603a2069cc2d02f22a7c074914710f21d145009177175a1b3409340c3800605e204dc02502f101d69bb8074812f3eec0b88163015a2aca03bccdf275a081a01bc163005200ce0998d9306da00cc0698f2b07423ecc03b816f02ce00dc04b96db01da099c85c81fb2365025e1178d9302a6025c10491b2812f069c924407786da034c03b8191006e3cac00181a91fca03f404d407781a63cac6f280c307423ecc01986d905aa04cc08082f31ebe56ac072806d07fe025c0ab8077245609dca9e8f7f125e1e0c0918ec2812f00cc0808133012e54f497087f4812f00cc0698f2b07423ecc6f282f32b563d7c08080c305aa01de7218077012e1d7c3c28ac71efe0c6c8d940e5827e08bc6c9910d12fa3f92069c15f006e015a019c03302be034a019cf2b07423ecc01980d3860600de73b813306da0d8c01b80d31f660e8416c8f2b02c204cc001916f2b560852069c36d026600dc1b18003045e076c07282152b56034c040882d2bd619441018b46806f0a4cad380371dcd04ce1b68db91e560534099836d1b723d44795414d8b063f92099c9071f6504b663d8714819b0334311412b815a1bf2092c6332e2d04860228fb70c2a0e9479d81ad035e1d3cab440f9808a4032072c12d005103061ca96b68157452c2358124813f08fc121831e80f7000c1098ce280eb38346ce8e0a809341ac162402b83f20b2c806402580ea00b40908025035202140248003152a00ac29d86e3228e2a3413e887d10f621e43f888190ff21d143978a9b013e127c32a8a9f11ae47a43528a610366027407283db068201ea03ac025065e00b409081a9010a01240018075096a2a548a3887b10f21fe43a2872f153600ac546807b01ca19fc53083eb27362a7a03dc6e3032625a426884ef07c20742015c02503520214016853b02425fec015962080eb01d40168121004a06a40428049241202ac9518a95151a298405a86e300f502ae0908a7117fe298203ac02d024200940d4808513921c7c29d8527005705240724025800600ac01283aa8057048400187cd0f961d148119040804b00ac090802d00060cbc0128a9b0e5e355c437886710e6441c81187790fa6168c8969147075a02acbb78839265a01d409980f909ee201c3ff87a70ee60a8c060819d2a8a067a07cc40b080e168203ac72f0aee21c2012c07509de009203ac6d70df100960018025015a00a2012c02b010a01d4090802d004a2a54371929d0a5603e40954075805604840168003096a12f40428a950dc6451c14c887b10f222043fc87450fa61cbc1d58a9b065e086c50784ef029a133403a83cd152a12d435d86f70fa2283c2f98a9d09de488c2828a9f07ba133c0a082a11986384a015c02d024200ac07cc14902b203961fc8a70805700b429d8121009215b428380032c4200ac25a88a511522a5454686e3228e) (ReplayFast.packedGroup 6 0x1bd437c844d0d960cbc11980750666033c07a8e0880eb000c0d183ab0f9a1d1403d832d16e50196146801680b712ec11a8066806b005c11a80ef003e005c01a82c1057e09a40fa8a6c802f005c0d581e7002e2dcc00986cf007a021200bc013002e016a01ec00506be000c38c88710e9244c200fc01f007a06d4905801700e500f600f803d046a08dc048803590c600d201ed4b101a24c8200fd695241602140d5801f046a482c01e8b5700c202a201ec00304261f345558a6c803f05e4536801f00ba019200fc1e716e629b4322819902f2157c07580052416000c367803d003e0e440d480730e2e1b6443888730e921f4c1d5832f0df213bc1cb857280cb05e42af80eb0332001423282a705a207dc15782b1003608ec1b3839104d5017623981fa807b000c367801f00ca2b3456492351595007e5b08b7d246a2e0a00dc03d00361bac00f86cd03b1006e90580eb007a4574232805d00360b440fb82b906de22da02ec1e716e6053c367805d193209642978b6080bb0de4536403da41652c40758bdf036e0a9c12d820d03d1006e905801b0db206ac00fc4b7029e0aec97d87b10fee4d349fc915080370a2413982308027076c00981092226482c080831d003609bc02e8045003e15fc007401f9e32007c71a923701863bc40c98eb0803f06540cb8ef122463ac2009c013003706bc0bc8581041d004e0bc855701fa004c01e818926ee062c0ed80050e1607440508237003e006c2638cbf1c1100f60bc81db299a004c07e80451231004e009811902f21c2c00281d123c2023c122808d014205e43858005024e03f40a98b8b03a247840478245011a057407386d9046e0642009c57f02f100160f2807502f200f428f851d0aba156c009870b02ae02240f38005046d022603a870b002605e42ad855d007a147428f815703ce0714002c6d9048e04a400286f5076e01a41df821d20a901d60ac803d833201d400986fd141e4a640bc855d0e1607ac064803c80eb01d44318f5102f2558401e407580ea098c0bc8093011200f2049d35d00b101d60bc855d00ea024c5829085222602dc01e407582f2156c2ae80130e1606640f3839501aa1b6412383190dea41541db804f013e091201ec013007a4c8402dc1b500e501360fe86fc807b38240bc855d0ab6332408d8f8902f2156c08d855d0a7e290a009c1272d164eb483581990432098c00981ef04e20aa2009c21904c606640bc870b0dda004c1a9835d0099004e093968b275a41ac9d4821902f21c2c1ad805b0dda07f40a0803d0332098c1ca80130a7e07c4174403d84a6079c0cc81270e160e440df97cd007a1b2c18097df00e900f60cc826304e206fc43182531dca0494364929903ce5f340938179000e04540b6803c8433049cb45825320d65d4210ac1a9010901d6181823700ea061a098c2371ac900f67598131303e00f2107c1ad03fa0462104c6bd05921a22100d3c51b460e6c1cc82830d8107ce2b28d80834f159416581f90445021e0ac839a80bf15a46c04033801203647a88491039200247a880d90922017c405803300170094078400980be457404380090922125c2c681c9007e0e6443b83550015021e02f81a7010e07cc51e900d08e2033c1048b930a420b2a0f9c087034e457443b838503e60b8c1cc41f3a6420e340b881c5860600a2043c1a722ba10bc24784890392021c22e81c4810f457451e8877010e4a6c03141a7a2ba017c378841b03e6123c0e4880b0402106c1cc839d10ee1c3c1aa83610d062674aea81a70321080620d81f3091e202c0e4803f08ae1bcc0a38537271223440c041f380be086c51e405f84fa017a0e5c70f06c2215205ed0470595017e0748f51147a072c8ae8399261a04fc08f822903660e74238943f059e02bc07580e91ea202f402f8148817b047c9ad83991ea24a6c4fd8159017a1bc4365899d00a6575a05ec0870179072e0748f51070a0e34039414983f20b2c44c4101846a05e2064c15301910386039829f04f61854019838d0592080419281f3041d00ce13d829f0c2a01cc11a810101c24684019929b02c646ccaa08fe4806701cc13d829f0c2a038408091a1029208d4417809100520dec0198231045609d413c865f017210dc2e8933f2a121bf48c484fb043103860398241020220bc38780e110c20da43ac86fd015a046cc318e0881c3040435e825101c22f1410a8e0881735e9c89a40a782b21c3429f8a1f014e072a055c159096202e202ec05d01560a3611a8072815707440f380ab051a329c05a8003246a2cbc1988b6c851b041c19881aa8157079400a40138156004a07cc0f9002504860908012802f005c009427d853a004a13bc323002509be1b9801280031a1400040358d0a00d2008c0110025099e503801284cb1a14200405980b2004a006c00d00250116022801284c70f8c00940b18162004a007c00f0025046608c801282b7056c009425387a6004a081c1030025045608a801280131a1400441298252004a125c29b0025091e235801280a3014400940238046004a122ccd70025090e3498012847f32f4009423d9bfe004a114cccb002506fe0df8012844f207c00942218f16004a10ec7db0025086e34283c4842b1a148fe42118d0a3b4a107c6852b89082634287ea806300c400942079a4e004a101d827002508063428cce83fb))) (q (ReplayFast.packedGroup 6 0x214806800d03523cfc6b989291cb645ca00dc0050002403400680111185005e37f8084802759bc1ea83d71396571c2744005802e0004002819900360e44137803d020e0cc400081e7009200f407882910352041c14a82b706f60fcc1d381cf0f9e431c99540058002001400a803d01de015c0a782bb000205e400d81e7009200f4009800506921f0c3e087c522021df407881a100860af40d4864504725f040cd819d2d021adc08580a50d4a0b840e38247020d00f60008013007a021200dc00102f2157c00d403d800200141af801b007a1b640f38c7b000606a438d802910e60d3c05f403d80e600040f3826f194e00f2013cd81297216c2011c13f004606cc075966f083601e402c801b00aa03a49d6906b0a0a0504040804b02b201849ad81e30312061c044805d0906144c03e804f004d022603c8876809704fc0d9804a8103008c074801b00b2159470f405581d2006c09f8023036603ac20d807900b24eb40d38505028201540ac804b8096397a02ac0791c11008e00d811f00f203a4075816104524eb40d384390046015203cc13b0002106c074850480970e6c1cc8237009607742f84075800203aa030c0ab12cd0166000814708361124282857f01f1006e0cc801b00c201d402c8394803701d400080052226098400981790ac603ac05a801b04590186030911300e501de12586fc80c301d4000806101d605e40098005072a011c049807702ea057c0b981fe80ef01d4000801300c200141ca804729f60f7c075802d03ce078c0bc805d00ee35042cc8a0f0dfa1c2c03c815106c21f5c1224079859e31d400080f70fae11cc0a983bf016101860008179002600142b1401b8036005202cc6d90002004c0028391008e00b416183832be6081c37c805906d101260008013010900ee06b801080730364008c001005a011c02490850022059c37e4011800200b40238049210a1bf40238001005a012484281b1026e01c4387881b03d6097c0308079027a00e40b7814d28124f2c5078fe50076004465087d9037a10c40c7401180761c3c000816306a60314228829500220bfa03cc0e302c61afa030c00102f201240d8813700724214387817d02ca05ec22b8453005e4efc7f2819f03ae0d748fd8277065208f401a8f36809306bc1074047805a000402380130232003c3ac815b1c3d011e04280010dfe158c02380eb0595011e016870f0002158c2b281b50332444c075810304de558423780f3008e0db41a98099048a4b4437e4047947e35940e589872c0500d6001810706f603c2017c08d029a1bf2016d863005e00b4000803501d206642b280eb05c60b2c7f04035805e00b43878001006a0824ae492b306d62244895820301d2012201ac1991b4615940228585058d00be016800130c603a407680f301d600bca98808925661414186814106aa0204087402f805a000407580f301da03a4c31802f0a0a0b2c0a0813b24d62262017c02d000203a407581f8805b000401681990ad600d48359223005e52e409d80b30b6100d60cc856b008a16147f0402d800200b400980450b0a15ac806402d808200042b1922320d61c3c5208149278a049405b8285050600b2017cda3245607ca00fc00102de00c4091813504cd006608985010231002e13a935d12520d5c6fd4001801603c400c800080170094070800304ba002a00cc65f073e44d2005c0010016018414f865f226a02e444085d10fa6006400188d707521b343994019800203bc005cbf50015000600f8235002e0c1c00c820b006a0e54130802f016a000411680c7008e0092017c01f002e0c1c11a80192e9e0344017809c80c300940ef402f8db21be419f834107b5006600c801f046a03bc0128215053e000c31d8017060e08d422c83ad1d561f3c3e6808510321d148248079173614ac1af830b0182157432a81ec8033007c04e800b002e0aec36c829f2e320dc483387cb07520cbc00c8028803f02741528003003e00a41c18025010a01845d8401f854a0274017801f054a00945d8809f0916305204fca011092093a00fc2a5004a000c31d809d016a00bc04f801f176230542118256813f0a9431d801504aa2ec204ec073013a0384012409d846a03841264001806a005400080b5013a08b400b80b5084a052c375810d03b2317cbc3409d80ea028a000c001025d00d62a88034812703f40fc408f9fca03ac2b3408d824a114c31a408990620e3c2b2407d859244aca528328804f0e741a88281050602bc07b81c3004d01ee2cc86fd060205bc03e824280eb0c1c00b406b98d6498a032cf3b01763c040c9935b05163b4202dc05b006a15fc08c405b80ca016c29d80350e1a01ac0aa80cd008a0d6cc04406b80ca1bcc29d812080cb059c29d800f0241016e2c18035806a016c009800101a25d4c1a2405b80b60d0c01a80650606162c99088c280cb00a402dc035003e12cc00e96d90042058caed94331b9100d601a853b09f6163201ac4b3003a007ca758a3d0a7612cc01095c90b19007e2a780e9003e099424584970922482436487870a765fe4bfd801f0a060b4c01a805b00d6202c0b4830080b7580c098403583aa074c176401fa4121aec04e401780ca00d400b801f01a202b4048401f802e4c8402d801f14da0a7c108861480b7005c01a82350e16000425d809100b65d3403286d90492) (q (ReplayFast.packedGroup 6 0x400280450032001c01680590b0a0484110801a800f0004001811901ca07f2002c0030a06000400181ad03a2003c08c800501d2255407e8e1e800b000c00081d1001e046409080e912a9000e009800302b201cc009800302b2001400580270012073460f80288007002400180290002001400480130016009c25e9299016a191c042839706da2f4a002c0130022001c039800d002e00140bb80d902fa421445040058026003400b80070e1a01cc00a80210db20a1c0024017800e005401080130e1a01cc0088513194900560068fe5002a11ec041401580220074004400d800e01cc008807502e205ac1759329002d001e0098009010a0054b5e80df000e003400f804b10ce408c996914715c9003600a802523c60032003c0010026037cb5e8011010a002400a843917aa28b4091804b10ce408c0038839228e2db2003c001002600440428009002a037c21c8a2d0246012c43987d304822f540ac96bd000606a4014817d00d6008c1d58007065e01da00ec17d0121006e00e8fe2802300040768013003605643869047010a002400a807304fa00ac0a2900d00223f8a015c6d9141e01047f1401b8002004c21c870d208e01d40428009002a1d8c07688cb00ca543448e4015800214cc07580b4802700240548649010a06a4001919d002900460008023004d00260008009002603ac0048013003602d4042804f002a06a400891870ae9006e004801b0055005e0108fe48027005c00540098002021438680330016009c0d484bd002600bc36c87e5043e00fc5e281fd0012032c795402f8066002c013802f0062058c9ea81ea806300040148303008e07aa017c013010a00cc0058027006206a4386802f00525024784810705ae0b7478e83471ccd00be11b8001010a06a479580130066002c0138031097a1c340238351281202d4a038cd31e123c7408382db1cce060c0bf82f48027000404280330016009c01884bd035200d401b807302b2011c77e8013007200bc06a812a805f01cc9df802f03c209444d1822f030100e6a7d83df134604ac01740378e1a1b6401f86f530c63caa01ac011010a06a4019800b004e0b7c89a887f11021d243e9803506da00dc01e801d060604cc10f9188806f1a2c2958574806b00a41d5832f025500c600080310dae05bc33186f703760b9c7174033810a00440d4803301be041c01a857103563bf4148822501e100ce04281a900665bb401b8fe5001200e423d837480730c5c0394037a446019c0104033800202140d48f2b1e7e00842ac807300464c82004c0371e55001e0048075009202d4003803300723cec07d8fb680730004004811f00ea02d40038599009200cc01c8069061e060c0b8803b046e0904102403b8002047c03d932100860eba01cc03b009a00e4014404d84820b8c1b440338022000c0d1864710d20212003c001001201a4038833d034a0d040a180eb000e01340fc80530a2600ca026c001010a26ac00d81530a3a045a003c0010dde047c042813f19a601344d5846f0036054c0038526809b000408f81f9061e01340008153048a232c0eb809b038101360268a3c80130004037811f0dfa261c19e83411346000409c814301d601240348071010a002401d813106da26ac465809880130004075807326060b8c00488cb1c11013e29580bc809b0bac704404b994e04b201cc003007100ce6d1800b0066000407593c50292012c854837680974f1408f80c8800b00141004049800a0c22023c005014d010e0028f468083001419d403f800a108201ec00504d900ee002806280730014172402f800a0d92013c0050ad100860028398803b00141cd401b800a159200bc0050acd004600282a4801b0014577400b801a0044000800b01ba005a005c01b148600440058001023e008435d84e5081e12ac06d801c80431be45e2810517de07e200ec0010d761b64272801d0c3e06347f9401d801607e426e852905c6071200dc0110016000429f80ff01a6114c00b801b02220724026401b800a000413b808e802f396c11f89f0802300140058001023e003400b801b03d63d440088fe508a61664017803904ee0e6c13f83288037005c000811f0036034c40d8a3c8037005c00581f900361aecb7194eb1479006e002800b03f2290c00b800d0002047c00d93c500be0b8c28c833a8037033c1134017801a000403f801700da01c408980b314ca1bf496885b0802f0014a66807f001a002c000811f1036005c09c825f14861bf429f802f08a605bc0a6804706b20bc42d884c104ee2c0c11b401780fe000408f881b001a29942d892d10dfa516c70f400db0c6005a005c001023e021400689ab0836206c00580411479002e000811f010a00344d5841b1036002c0568a3d09ae025472f400d801a3d4403f9863142100460008010801b0004006801183d6034c0c296ea801b3d44000801b001a004200dc1b900350036006900c803745cc83586f88017001400d801d0042009c01d80d706ae4d748b9950700160e6a013c0050002047c04289ab008e106c114803f0eb2009c128839b0a0a04ec1934021807a0076002801b01160d2c00e9163010a06a479f80d706ae4d748b99507064e021c6e4401b810a006c1a5801d0042458c021811d000a3f949578dc880870014ac890b7042e05641818399012d006e00d803d8002) (ReplayFast.packedGroup 0 0x800300b6000400180510006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36038 : (runProg 6 (evenMask 217) (s36038,get4 s36038 0) p36038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h96 h104 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36038 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R (R Z7832 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z964,Z4628,Z964,Z964⟩,⟨(R u4 Z1822 4),Z5694,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),Z6910,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3886,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1169,(R (R (R Z5128 u42 42) u86 86) u106 106),Z1169,Z1169⟩,⟨Z2018,Z5859,Z2018,Z2018⟩,⟨(R u117 Z2847 117),Z7176,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4254,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1338,Z5303,Z1338,Z1338⟩,⟨(R u124 Z2285 124),Z6234,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7394 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4476 u42 42) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1518,Z5479,Z1518,Z1518⟩,⟨Z2487,Z6562,Z2487,Z2487⟩,⟨Z3488,(R (R Z7611 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4676,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z5739,Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z6942,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4146 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u32 Z1202 32),(R (R (R Z5155 u42 42) u86 86) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u104 Z2071 104),(R Z6018 u47 47),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2914 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4298,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1381,(R (R Z5353 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2342,Z6322,Z2342,Z2342⟩,⟨(R Z3205 u128 128),Z7449,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4529,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u32 Z1618 32),Z5540,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2581,Z6646,Z2581,Z2581⟩,⟨Z3540,(R (R Z7681 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),Z4730,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,(R (R Z5769 u42 42) u106 106),Z1919,Z1919⟩,⟨(R u53 Z2758 53),(R (R Z7006 u31 31) u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4176 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1265 121),(R Z5189 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),(R Z6090 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2940 121),(R Z7263 u31 31),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4346,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1436 124),Z5393,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u78 Z2384 78),(R (R Z6400 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3317,(R (R Z7488 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4562 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨Z2639,(R (R Z6730 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3593,Z7744,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3861,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1129,(R (R (R Z5078 u42 42) u86 86) u106 106),Z1129,Z1129⟩,⟨(R u104 Z1966 104),Z5803,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2809 53),Z7070,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4216 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1311,Z5264,Z1311,Z1311⟩,⟨Z2230,(R (R Z6166 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u57 Z3010 57),Z7299,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4386,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1487,Z5447,Z1487,Z1487⟩,⟨Z2448,Z6466,Z2448,Z2448⟩,⟨Z3376,(R (R Z7545 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4584 u42 42) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1782,(R (R Z5664 u42 42) u106 106),Z1782,Z1782⟩,⟨(R Z2691 u60 60),(R Z6845 u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3644,(R (R Z7791 u31 31) u47 47),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R (R Z7848 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z969,Z4644,Z969,Z969⟩,⟨(R u4 Z1834 4),(R (R Z5709 u42 42) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),Z6920,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3958,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,(R Z5136 u86 86),Z1177,Z1177⟩,⟨(R u104 Z2057 104),Z5871,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z2881 u64 64),Z7181,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z499 15),Z4272,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1349,Z5312,Z1349,Z1349⟩,⟨(R Z2316 u47 47),Z6278,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7410 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4496,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1545 78),Z5493,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u104 Z2495 104),(R (R Z6568 u64 64) u128 128),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3495,(R Z7634 u31 31),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3778,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z4690,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R (R Z5754 u42 42) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z301 15),(R (R (R Z4151 u42 42) u86 86) u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5163 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u104 Z2077 104),Z6030,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u57 Z2920 57),(R Z7229 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4312,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1391 u123 123),Z5359,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2347,Z6342,Z2347,Z2347⟩,⟨Z3209,(R (R Z7458 u31 31) u47 47),Z3209,Z3209⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4538,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z5545 u42 42) u106 106),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2598,(R Z6678 u47 47),Z2598,Z2598⟩,⟨Z3563,(R (R Z7687 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3827,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1070 u86 86),(R Z5062 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1942,(R (R Z5775 u42 42) u106 106),Z1942,Z1942⟩,⟨(R u53 Z2762 53),(R Z7019 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4188 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1274 121),Z5210,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R u121 Z2944 121),(R (R Z7277 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,Z4361,Z599,Z599⟩,⟨(R Z1470 u31 31),Z5406,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u78 Z2394 78),Z6412,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3337,Z7502,Z3337,Z3337⟩⟩,⟨⟨Z885,(R (R Z4566 u42 42) u106 106),Z885,Z885⟩,⟨Z1741,Z5571,Z1741,Z1741⟩,⟨(R Z2660 u123 123),Z6781,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3613,Z7759,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3874,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1153 u31 31),(R Z5087 u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5821,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u53 Z2819 53),Z7087,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4226,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R (R Z5270 u42 42) u106 106),Z1317,Z1317⟩,⟨(R Z2239 u123 123),Z6178,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3014 57),(R Z7334 u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4398,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1498,Z5460,Z1498,Z1498⟩,⟨(R Z2452 u79 79),Z6486,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3413,Z7568,Z3413,Z3413⟩⟩,⟨⟨Z932,(R (R Z4588 u42 42) u106 106),Z932,Z932⟩,⟨Z1794,(R (R Z5668 u42 42) u106 106),Z1794,Z1794⟩,⟨(R u124 Z2697 124),(R (R Z6862 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3675,Z7799,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4654,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R (R Z5713 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z6925,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,(R Z4126 u86 86),Z225,Z225⟩,⟨Z1181,(R Z5144 u86 86),Z1181,Z1181⟩,⟨(R u104 Z2061 104),Z5966,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 Z2891 104),Z7188,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z529,(R (R Z4276 u42 42) u106 106),Z529,Z529⟩,⟨(R Z1367 u31 31),(R (R Z5330 u42 42) u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2321 u47 47),(R (R Z6292 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3158,Z7430,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z704 78),Z4508,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1594,(R (R Z5522 u42 42) u106 106),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6598 u31 31) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3528,Z7644,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3787,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z4702,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R (R Z5760 u42 42) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),(R Z6979 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4157 u86 86),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1233 u96 96),(R Z5174 u86 86),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u104 Z2081 104),Z6046,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u57 Z2927 57),Z7244,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4328,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1395 32),(R (R Z5374 u42 42) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2356,Z6354,Z2356,Z2356⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z7473 u64 64) u128 128),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4553 u42 42) u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u1 Z1663 1),(R (R Z5550 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R (R Z6698 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3574,(R (R Z7702 u31 31) u47 47),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3831,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1090,(R Z5066 u86 86),Z1090,Z1090⟩,⟨(R u104 Z1951 104),(R (R Z5781 u42 42) u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2782 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4196,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R (R Z5225 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2215 u47 47),Z6122,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2953 57),(R (R Z7289 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4366,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1474,Z5414,Z1474,Z1474⟩,⟨Z2430,Z6430,Z2430,Z2430⟩,⟨Z3352,(R (R Z7511 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z890,(R (R Z4570 u42 42) u106 106),Z890,Z890⟩,⟨Z1761,Z5577,Z1761,Z1761⟩,⟨Z2666,(R Z6797 u31 31),Z2666,Z2666⟩,⟨Z3618,(R (R Z7765 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3878,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1157,(R (R (R Z5105 u42 42) u86 86) u106 106),Z1157,Z1157⟩,⟨(R u104 Z2007 104),Z5841,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2833 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4234,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1326,Z5281,Z1326,Z1326⟩,⟨(R (R Z2263 u42 42) u60 60),Z6206,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 Z3094 124),Z7349,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4408,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1502 32),(R (R Z5466 u42 42) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),Z6494,(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨Z3420,(R Z7579 u31 31),Z3420,Z3420⟩⟩,⟨⟨Z945,Z4598,Z945,Z945⟩,⟨Z1805,Z5676,Z1805,Z1805⟩,⟨(R u124 Z2701 124),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3684,(R (R Z7814 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4666,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z5723,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z6934,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4134 u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1187 32),(R (R (R Z5150 u42 42) u86 86) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u104 Z2066 104),(R Z5994 u31 31),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2898,Z7194,Z2898,Z2898⟩⟩,⟨⟨Z543,Z4286,Z543,Z543⟩,⟨Z1373,Z5334,Z1373,Z1373⟩,⟨Z2328,Z6306,Z2328,Z2328⟩,⟨(R Z3181 u64 64),Z7440,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4520,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5530,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6628 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3534,(R (R Z7657 u31 31) u47 47),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3797,Z88,Z88⟩,⟨(R u53 Z1032 53),Z4714,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),(R (R Z5764 u42 42) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2754 53),Z6997,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4166 u86 86),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1242 57),(R Z5182 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),(R Z6066 u31 31),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2932 121),(R Z7254 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4334,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1424 124),(R (R Z5378 u42 42) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2377,Z6382,Z2377,Z2377⟩,⟨(R (R Z3258 u123 123) u128 128),Z7484,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4558 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5557,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R (R Z6710 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3583,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R Z5072 u86 86),Z1098,Z1098⟩,⟨(R u104 Z1962 104),(R (R Z5788 u42 42) u106 106),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2805 u86 86),Z7037,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4209,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1300,Z5251,Z1300,Z1300⟩,⟨Z2220,Z6138,Z2220,Z2220⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7293,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4380,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1479,Z5427,Z1479,Z1479⟩,⟨Z2438,Z6453,Z2438,Z2438⟩,⟨Z3359,(R (R Z7530 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z905,(R (R Z4576 u42 42) u106 106),Z905,Z905⟩,⟨Z1765,(R (R Z5653 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2673,Z6825,Z2673,Z2673⟩,⟨Z3635,(R (R (R Z7775 u31 31) u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3882,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1163,(R Z5109 u86 86),Z1163,Z1163⟩,⟨(R u104 Z2011 104),Z5849,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u117 Z2843 117),Z7148,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4246,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1331,Z5294,Z1331,Z1331⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6222 u47 47),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R (R Z7369 u31 31) u64 64) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z692 78),Z4420,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1509,(R (R Z5471 u42 42) u106 106),Z1509,Z1509⟩,⟨Z2481,(R Z6534 u31 31),Z2481,Z2481⟩,⟨Z3460,(R (R Z7596 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z954,Z4620,Z954,Z954⟩,⟨Z1815,Z5685,Z1815,Z1815⟩,⟨(R u124 Z2709 124),Z6905,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3719,(R (R Z7826 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R Z7843 u47 47),(R u1 Z12 1)⟩,⟨Z966,Z4632,Z966,Z966⟩,⟨(R u4 Z1827 4),Z5696,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2723 53),Z6913,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3902 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,(R Z5130 u86 86),Z1172,Z1172⟩,⟨Z2021,Z5862,Z2021,Z2021⟩,⟨(R u117 Z2848 117),Z7178,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4258,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1339,Z5305,Z1339,Z1339⟩,⟨(R u124 Z2287 124),Z6246,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4484,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1532 78),Z5481,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u104 Z2489 104),Z6564,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3489,(R (R Z7626 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4678,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z5741,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),(R Z6943 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,(R Z4148 u86 86),Z281,Z281⟩,⟨Z1205,(R (R (R Z5156 u42 42) u86 86) u106 106),Z1205,Z1205⟩,⟨(R u104 Z2072 104),Z6022,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2916 57),(R Z7206 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4300,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1384,Z5355,Z1384,Z1384⟩,⟨Z2344,Z6330,Z2344,Z2344⟩,⟨(R Z3206 u128 128),(R Z7450 u47 47),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z758,Z4530,Z758,Z758⟩,⟨(R u32 Z1620 32),(R (R Z5542 u42 42) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2582,(R (R Z6650 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3543,(R Z7682 u47 47),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3809,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),Z4732,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,(R (R Z5770 u42 42) u106 106),Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4182 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R Z5192 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z6094,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2941 121),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4350,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1441 u96 96),Z5401,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2388,Z6402,Z2388,Z2388⟩,⟨Z3319,Z7490,Z3319,Z3319⟩⟩,⟨⟨Z859,(R (R Z4563 u42 42) u106 106),Z859,Z859⟩,⟨(R Z1734 u42 42),Z5566,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2645,Z6740,Z2645,Z2645⟩,⟨Z3594,(R Z7745 u47 47),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,(R Z5081 u86 86),Z1135,Z1135⟩,⟨Z1975,Z5812,Z1975,Z1975⟩,⟨(R u53 Z2810 53),(R Z7073 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4217,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,Z5266,Z1313,Z1313⟩,⟨Z2233,(R (R Z6168 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u57 Z3011 57),Z7303,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4388,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1495,Z5448,Z1495,Z1495⟩,⟨(R Z2449 u79 79),Z6474,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3378,(R (R Z7551 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4585 u42 42) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1787,(R (R Z5665 u42 42) u106 106),Z1787,Z1787⟩,⟨(R Z2692 u60 60),(R (R Z6847 u64 64) u128 128),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3647,(R (R (R Z7793 u31 31) u64 64) u128 128),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7849 u47 47),(R u65 Z20 65)⟩,⟨Z970,Z4646,Z970,Z970⟩,⟨(R u4 Z1838 4),(R (R Z5710 u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2727 53),Z6922,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3966,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,(R Z5137 u86 86),Z1178,Z1178⟩,⟨(R u104 Z2058 104),Z5954,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7184,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4273 u42 42) u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R Z1363 u31 31),Z5315,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2318 u47 47),(R Z6284 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7413,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4498,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5494,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u104 Z2498 104),(R Z6582 u31 31),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3498,(R Z7640 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3780,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4692,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1887 53),(R (R Z5755 u42 42) u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2747 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z304,(R (R (R Z4152 u42 42) u86 86) u106 106),Z304,Z304⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5168 u86 86),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u104 Z2078 104),Z6034,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z2921 57),Z7234,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4314,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1392 u123 123),Z5361,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2348,(R (R Z6346 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3211,(R (R (R Z7460 u31 31) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u32 Z777 32),Z4540,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z5546 u42 42) u106 106),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2601,Z6682,Z2601,Z2601⟩,⟨Z3566,(R Z7688 u31 31),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3828,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1079,(R (R (R Z5063 u42 42) u86 86) u106 106),Z1079,Z1079⟩,⟨(R Z1945 u40 40),(R (R Z5777 u42 42) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2763 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4189,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1276 121),Z5213,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,Z6110,Z2198,Z2198⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7286 u64 64) u128 128),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u15 Z612 15),Z4362,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1471 u31 31),Z5407,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2395 u106 106),(R Z6414 u31 31),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3339,(R Z7503 u31 31),Z3339,Z3339⟩⟩,⟨⟨Z887,(R (R Z4567 u42 42) u106 106),Z887,Z887⟩,⟨Z1744,Z5573,Z1744,Z1744⟩,⟨(R Z2661 u123 123),(R Z6784 u31 31),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3614,(R (R Z7762 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3875,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1154 u31 31),(R Z5088 u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2003 u47 47),Z5833,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2820 53),Z7108,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4228,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1319,(R (R Z5273 u42 42) u106 106),Z1319,Z1319⟩,⟨(R Z2240 u123 123),Z6182,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z3015 57),Z7339,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4402,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1499,Z5462,Z1499,Z1499⟩,⟨(R Z2453 u79 79),(R (R Z6489 u64 64) u128 128),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3415,Z7574,Z3415,Z3415⟩⟩,⟨⟨Z935,Z4590,Z935,Z935⟩,⟨Z1799,(R (R Z5670 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2698,(R (R Z6868 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3677,(R (R Z7802 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4656,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R (R Z5715 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z6928,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,(R Z4128 u86 86),Z228,Z228⟩,⟨Z1182,(R Z5146 u86 86),Z1182,Z1182⟩,⟨(R u104 Z2062 104),Z5970,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2892,Z7190,Z2892,Z2892⟩⟩,⟨⟨Z535,Z4278,Z535,Z535⟩,⟨Z1368,Z5331,Z1368,Z1368⟩,⟨Z2322,Z6294,Z2322,Z2322⟩,⟨Z3175,(R Z7431 u47 47),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z706 15),Z4510,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1597,Z5523,Z1597,Z1597⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3530,(R Z7649 u47 47),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3789,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z4704,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1905 117),(R (R Z5761 u42 42) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4158 u86 86),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5176 u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u104 Z2082 104),Z6050,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u57 Z2928 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4329 u42 42) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1405 32),(R (R Z5375 u42 42) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2362,Z6358,Z2362,Z2362⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7479,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4554 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5552,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,(R (R Z6700 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3575,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3832,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,(R Z5068 u86 86),Z1093,Z1093⟩,⟨(R u104 Z1952 104),(R (R Z5782 u42 42) u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2784 117),(R Z7034 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4198,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1282,Z5231,Z1282,Z1282⟩,⟨Z2216,Z6126,Z2216,Z2216⟩,⟨(R u57 Z2955 57),(R Z7290 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4368,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1475,Z5417,Z1475,Z1475⟩,⟨Z2432,(R (R Z6446 u64 64) u128 128),Z2432,Z2432⟩,⟨Z3353,(R (R Z7521 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z892,(R (R Z4572 u42 42) u106 106),Z892,Z892⟩,⟨(R Z1762 u106 106),Z5582,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,(R Z6803 u47 47),Z2667,Z2667⟩,⟨Z3619,(R Z7766 u47 47),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R Z5106 u86 86),Z1158,Z1158⟩,⟨(R u104 Z2008 104),Z5842,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u117 Z2834 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4237,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,Z5283,Z1328,Z1328⟩,⟨(R Z2264 u42 42),Z6214,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u124 Z3098 124),(R (R Z7361 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4414,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1504 32),(R (R Z5467 u42 42) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6498 u31 31),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3422,Z7580,Z3422,Z3422⟩⟩,⟨⟨Z948,Z4600,Z948,Z948⟩,⟨Z1808,Z5680,Z1808,Z1808⟩,⟨(R u124 Z2703 124),Z6885,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3686,(R (R Z7817 u64 64) u128 128),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4668,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5730,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2738 117),Z6936,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4136 u86 86),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1190 32),(R (R (R Z5151 u42 42) u86 86) u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u104 Z2067 104),Z6002,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u104 Z2901 104),Z7197,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z544 u79 79),Z4290,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1375,Z5336,Z1375,Z1375⟩,⟨Z2332,Z6310,Z2332,Z2332⟩,⟨(R Z3182 u64 64),(R Z7441 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4524,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5532 u42 42) u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2560,Z6634,Z2560,Z2560⟩,⟨Z3536,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3799,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1033 53),Z4716,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1913 117),(R (R Z5766 u42 42) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),(R Z6998 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z334,(R Z4170 u86 86),Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5183 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),Z6074,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4338,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 Z1429 124),(R (R Z5380 u42 42) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u78 Z2378 78),Z6386,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7485 u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4559 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5558,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R (R Z6712 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3586,(R (R Z7738 u31 31) u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3840,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,(R Z5074 u86 86),Z1100,Z1100⟩,⟨(R u104 Z1963 104),Z5800,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2806,Z7038,Z2806,Z2806⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4210,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1302,Z5254,Z1302,Z1302⟩,⟨Z2222,Z6142,Z2222,Z2222⟩,⟨(R u121 Z2977 121),Z7295,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z645,(R (R Z4381 u42 42) u106 106),Z645,Z645⟩,⟨Z1481,Z5429,Z1481,Z1481⟩,⟨Z2439,Z6454,Z2439,Z2439⟩,⟨Z3372,(R Z7531 u31 31),Z3372,Z3372⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4581 u42 42) u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1771,Z5659,Z1771,Z1771⟩,⟨Z2678,(R Z6826 u47 47),Z2678,Z2678⟩,⟨Z3637,(R Z7780 u31 31),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3883,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1164,(R Z5111 u86 86),Z1164,Z1164⟩,⟨(R u104 Z2012 104),Z5852,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u117 Z2844 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4248,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1335,Z5296,Z1335,Z1335⟩,⟨(R u124 Z2274 124),Z6226,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7380 u47 47),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4473 u42 42) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1511 32),(R (R Z5472 u42 42) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u104 Z2482 104),Z6542,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3462,(R Z7597 u31 31),Z3462,Z3462⟩⟩,⟨⟨Z956,Z4622,Z956,Z956⟩,⟨Z1816,Z5687,Z1816,Z1816⟩,⟨(R u124 Z2710 124),Z6907,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3721,(R Z7827 u47 47),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R (R Z7845 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z967,Z4636,Z967,Z967⟩,⟨(R u4 Z1828 4),Z5703,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),(R Z6914 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3906,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1175,(R Z5131 u86 86),Z1175,Z1175⟩,⟨Z2023,Z5864,Z2023,Z2023⟩,⟨Z2859,(R Z7179 u31 31),Z2859,Z2859⟩⟩,⟨⟨(R Z490 u106 106),Z4266,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1340,Z5308,Z1340,Z1340⟩,⟨(R Z2290 u106 106),Z6254,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7399,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4488,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1533,Z5486,Z1533,Z1533⟩,⟨(R u104 Z2491 104),(R (R Z6565 u64 64) u128 128),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3491,(R (R Z7629 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z4686,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),Z5748,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z290 15),(R (R (R Z4149 u42 42) u86 86) u106 106),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1215,(R Z5158 u86 86),Z1215,Z1215⟩,⟨(R u104 Z2073 104),(R (R Z6026 u64 64) u128 128),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2917 57),(R Z7212 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4306,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1389 u123 123),Z5356,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2345,Z6334,Z2345,Z2345⟩,⟨(R Z3207 u128 128),(R (R Z7452 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4532,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1623 32),(R (R Z5543 u42 42) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2583,(R (R Z6652 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3547,(R (R Z7684 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5057 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,(R (R Z5772 u42 42) u106 106),Z1931,Z1931⟩,⟨(R u53 Z2760 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4184 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),Z5204,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R (R Z6098 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),(R (R Z7271 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4354,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1447,Z5402,Z1447,Z1447⟩,⟨(R u78 Z2389 78),Z6406,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3331,(R Z7492 u31 31),Z3331,Z3331⟩⟩,⟨⟨Z864,(R (R Z4564 u42 42) u106 106),Z864,Z864⟩,⟨Z1735,Z5568,Z1735,Z1735⟩,⟨Z2649,(R (R Z6763 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3595,(R (R Z7747 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1150 u31 31),(R Z5084 u86 86),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1977,Z5813,Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z7077,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4220,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1315,(R (R Z5268 u42 42) u106 106),Z1315,Z1315⟩,⟨(R Z2236 u123 123),Z6170,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 Z3012 57),(R Z7304 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4390,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1496,Z5452,Z1496,Z1496⟩,⟨(R Z2450 u79 79),Z6478,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3385,(R Z7561 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z917,(R (R Z4586 u42 42) u106 106),Z917,Z917⟩,⟨Z1788,(R (R Z5666 u42 42) u106 106),Z1788,Z1788⟩,⟨Z2693,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2693,Z2693⟩,⟨Z3649,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R (R (R Z7850 u47 47) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4650,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R (R Z5711 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),(R Z6923 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4122 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1179,(R (R (R Z5138 u42 42) u86 86) u106 106),Z1179,Z1179⟩,⟨(R u104 Z2059 104),Z5958,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7185 u47 47),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4274 u42 42) u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1364 u31 31),Z5325,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2319 u47 47),Z6286,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7422 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4500,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1590,Z5501,Z1590,Z1590⟩,⟨(R Z2503 u128 128),(R (R Z6590 u31 31) u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3505,(R (R Z7642 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3784,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4694,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),(R (R Z5757 u42 42) u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2748 117),(R Z6973 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z310,(R Z4154 u86 86),Z310,Z310⟩,⟨(R Z1231 u86 86),(R Z5170 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u104 Z2079 104),Z6038,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u57 Z2922 57),(R Z7235 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4316,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1393 u123 123),(R (R Z5363 u42 42) u106 106),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2350,(R (R Z6348 u64 64) u128 128),Z2350,Z2350⟩,⟨(R (R Z3232 u47 47) u64 64),Z7464,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z797 78),Z4546,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z5547 u42 42) u106 106),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2602,(R (R Z6686 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3568,(R Z7694 u47 47),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1087,(R Z5064 u86 86),Z1087,Z1087⟩,⟨(R Z1947 u40 40),(R (R Z5778 u42 42) u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2780 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4190,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1277 121),Z5214,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u47 47),Z6114,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2946,(R Z7287 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z614 15),Z4363,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1472,Z5411,Z1472,Z1472⟩,⟨Z2428,Z6418,Z2428,Z2428⟩,⟨Z3341,Z7508,Z3341,Z3341⟩⟩,⟨⟨Z888,(R (R Z4568 u42 42) u106 106),Z888,Z888⟩,⟨Z1750,Z5575,Z1750,Z1750⟩,⟨(R Z2663 u123 123),Z6789,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3615,(R Z7763 u47 47),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3876,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1155 u31 31),(R (R (R Z5092 u42 42) u86 86) u106 106),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u104 Z2004 104),Z5837,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2821 53),(R Z7109 u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4229,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1320,(R (R Z5275 u42 42) u106 106),Z1320,Z1320⟩,⟨(R Z2241 u123 123),Z6186,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u124 Z3092 124),(R Z7340 u47 47),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4404,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1500,(R (R Z5464 u42 42) u106 106),Z1500,Z1500⟩,⟨Z2454,(R (R Z6490 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3417,Z7576,Z3417,Z3417⟩⟩,⟨⟨Z938,Z4594,Z938,Z938⟩,⟨Z1802,(R (R Z5671 u42 42) u106 106),Z1802,Z1802⟩,⟨Z2699,(R (R Z6877 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3680,Z7808,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4658,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5716 u42 42) u106 106),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2735 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z244,(R Z4130 u86 86),Z244,Z244⟩,⟨(R u32 Z1184 32),(R (R (R Z5148 u42 42) u86 86) u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u104 Z2064 104),Z5982,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2895 104),Z7192,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z540 u79 79),Z4280,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1370,Z5332,Z1370,Z1370⟩,⟨Z2323,Z6298,Z2323,Z2323⟩,⟨(R Z3179 u64 64),(R (R Z7433 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4513 u42 42) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5526,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6602,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,(R (R Z7651 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3791,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z4706,Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R (R Z5762 u42 42) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),Z6988,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z330,(R Z4160 u86 86),Z330,Z330⟩,⟨Z1235,(R Z5177 u86 86),Z1235,Z1235⟩,⟨Z2083,Z6054,Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z7248 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4330 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1418 u60 60),(R (R Z5376 u42 42) u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6362,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7482 u64 64) u128 128),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4556 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z5553,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2610,Z2610⟩,⟨Z3577,(R Z7727 u47 47),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3833,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1095,(R Z5069 u86 86),Z1095,Z1095⟩,⟨(R u104 Z1954 104),(R (R Z5784 u42 42) u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2785 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4200,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1288,Z5234,Z1288,Z1288⟩,⟨Z2217,Z6130,Z2217,Z2217⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4374,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1476,(R (R Z5421 u42 42) u106 106),Z1476,Z1476⟩,⟨Z2433,(R (R Z6448 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3355,Z7527,Z3355,Z3355⟩⟩,⟨⟨Z894,(R (R Z4573 u42 42) u106 106),Z894,Z894⟩,⟨(R Z1763 u106 106),Z5583,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2670,(R (R Z6805 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3620,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1160,(R Z5107 u86 86),Z1160,Z1160⟩,⟨(R u104 Z2009 104),Z5843,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2835 117),(R Z7143 u31 31),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4238,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1329,Z5288,Z1329,Z1329⟩,⟨(R (R Z2265 u42 42) u60 60),Z6218,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z7366 u31 31),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z690 78),Z4416,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1505,(R (R Z5468 u42 42) u106 106),Z1505,Z1505⟩,⟨(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R Z6530 u64 64) u128 128),(R (R (R Z2478 u40 40) u47 47) u64 64),(R (R (R Z2478 u40 40) u47 47) u64 64)⟩,⟨Z3424,Z7586,Z3424,Z3424⟩⟩,⟨⟨Z950,Z4605,Z950,Z950⟩,⟨Z1813,Z5681,Z1813,Z1813⟩,⟨(R u124 Z2706 124),(R (R Z6900 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3688,Z7823,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4670,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5734,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2739 117),(R Z6937 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4141 u86 86),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1191 32),(R (R (R Z5152 u42 42) u86 86) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u104 Z2068 104),Z6010,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u104 Z2904 104),Z7198,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R Z545 u79 79),Z4294,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1378,Z5338,Z1378,Z1378⟩,⟨Z2334,(R Z6314 u31 31),Z2334,Z2334⟩,⟨Z3183,(R (R Z7443 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4526,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5536,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2575,Z6638,Z2575,Z2575⟩,⟨Z3538,(R (R Z7666 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3801,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),Z4717,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),(R (R Z5767 u42 42) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4172 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1253 57),(R Z5186 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2121 121),Z6082,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),(R Z7261 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4342,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u124 Z1430 124),(R (R Z5381 u42 42) u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2382,Z6394,Z2382,Z2382⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z7486 u47 47),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4560 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5560,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6716,Z2634,Z2634⟩,⟨Z3589,(R Z7739 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3841,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,(R Z5076 u86 86),Z1101,Z1101⟩,⟨(R u104 Z1964 104),Z5801,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2807 53),Z7048,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z387,(R (R Z4213 u42 42) u106 106),Z387,Z387⟩,⟨Z1305,Z5256,Z1305,Z1305⟩,⟨Z2224,Z6150,Z2224,Z2224⟩,⟨(R u121 Z2979 121),Z7297,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4382 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1484,Z5430,Z1484,Z1484⟩,⟨Z2441,(R Z6457 u31 31),Z2441,Z2441⟩,⟨Z3373,(R Z7535 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4582 u42 42) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1773,Z5661,Z1773,Z1773⟩,⟨Z2679,(R (R Z6828 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3641,(R (R Z7788 u31 31) u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3884,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1165,(R Z5113 u86 86),Z1165,Z1165⟩,⟨(R u104 Z2013 104),Z5855,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2845 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4250,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1336,Z5299,Z1336,Z1336⟩,⟨(R u124 Z2276 124),(R (R Z6230 u64 64) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R Z7391 u64 64) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4474 u42 42) u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1513 32),Z5474,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2484,Z6544,Z2484,Z2484⟩,⟨Z3465,(R (R Z7602 u31 31) u47 47),Z3465,Z3465⟩⟩,⟨⟨Z958,Z4624,Z958,Z958⟩,⟨Z1817,Z5688,Z1817,Z1817⟩,⟨Z2715,(R Z6908 u31 31),Z2715,Z2715⟩,⟨Z3722,(R (R Z7829 u64 64) u128 128),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3730,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z968,Z4642,Z968,Z968⟩,⟨(R u4 Z1833 4),(R (R Z5708 u42 42) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3934 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1176,(R Z5134 u86 86),Z1176,Z1176⟩,⟨Z2029,Z5868,Z2029,Z2029⟩,⟨(R (R Z2880 u40 40) u64 64),Z7180,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z493,Z4270,Z493,Z493⟩,⟨Z1341,Z5309,Z1341,Z1341⟩,⟨Z2295,(R Z6258 u31 31),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7402 u31 31),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4490,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1536 78),Z5492,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2493,(R (R Z6566 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3493,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z4689,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1883 53),(R (R Z5753 u42 42) u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2744 117),Z6947,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z296 15),(R (R (R Z4150 u42 42) u86 86) u106 106),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1218,(R Z5161 u86 86),Z1218,Z1218⟩,⟨(R u104 Z2076 104),(R (R Z6028 u64 64) u128 128),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2918 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4310,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1390 u123 123),Z5357,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2346,(R Z6338 u47 47),Z2346,Z2346⟩,⟨(R Z3208 u128 128),(R Z7457 u31 31),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4537,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z5544 u42 42) u106 106),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2585,Z6674,Z2585,Z2585⟩,⟨Z3550,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3826,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5061 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1933,(R (R Z5773 u42 42) u106 106),Z1933,Z1933⟩,⟨(R u53 Z2761 53),Z7018,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4186 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z5207,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u106 106),(R (R Z6100 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2943 121),Z7274,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4356,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1469 u31 31),Z5403,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u78 Z2390 78),Z6410,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3335,(R (R Z7500 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z882,(R (R Z4565 u42 42) u106 106),Z882,Z882⟩,⟨(R Z1736 u42 42),Z5570,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2658,Z6779,Z2658,Z2658⟩,⟨Z3596,(R (R Z7753 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3873,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1151 u31 31),(R Z5086 u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5819,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u53 Z2818 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4224,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1316,(R (R Z5269 u42 42) u106 106),Z1316,Z1316⟩,⟨(R Z2238 u123 123),Z6174,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u57 Z3013 57),(R (R Z7306 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4394,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1497,(R (R Z5454 u42 42) u106 106),Z1497,Z1497⟩,⟨(R Z2451 u79 79),(R Z6482 u47 47),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3412,(R (R Z7563 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z926,(R (R Z4587 u42 42) u106 106),Z926,Z926⟩,⟨Z1789,(R (R Z5667 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u124 Z2694 124),Z6859,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3651,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R (R Z7851 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4652,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5712 u42 42) u106 106),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2729 53),Z6924,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4124 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1180,(R Z5141 u86 86),Z1180,Z1180⟩,⟨(R u104 Z2060 104),Z5962,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z7187 u64 64) u128 128),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z517,(R (R Z4275 u42 42) u106 106),Z517,Z517⟩,⟨(R Z1366 u31 31),Z5328,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2320,(R (R Z6290 u64 64) u128 128),Z2320,Z2320⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7425 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z703 78),Z4506,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1592,Z5504,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6594 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,(R Z7643 u31 31),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3786,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z4696,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),(R (R Z5759 u42 42) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2749 117),Z6978,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z323,(R Z4156 u86 86),Z323,Z323⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5173 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u104 Z2080 104),Z6042,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z2926 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4326,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,(R (R Z5373 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2351,Z6350,Z2351,Z2351⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7467 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z799 78),Z4548,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z5549 u42 42) u106 106),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2607,(R (R Z6688 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3572,(R (R Z7696 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1088,(R Z5065 u86 86),Z1088,Z1088⟩,⟨Z1949,(R (R Z5779 u42 42) u106 106),Z1949,Z1949⟩,⟨(R u117 Z2781 117),(R Z7031 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4194,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u121 Z1279 121),Z5220,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u47 47),Z6118,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2951 57),Z7288,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4364,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1473 u31 31),Z5413,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2429,Z6422,Z2429,Z2429⟩,⟨Z3351,(R Z7509 u47 47),Z3351,Z3351⟩⟩,⟨⟨Z889,(R (R Z4569 u42 42) u106 106),Z889,Z889⟩,⟨(R Z1760 u106 106),Z5576,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2665 u123 123),(R (R Z6792 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3617,Z7764,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3877,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1156,(R Z5103 u86 86),Z1156,Z1156⟩,⟨(R u104 Z2005 104),Z5839,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u53 Z2822 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4230,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,(R (R Z5276 u42 42) u106 106),Z1325,Z1325⟩,⟨Z2242,Z6194,Z2242,Z2242⟩,⟨(R u124 Z3093 124),(R (R Z7342 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4406,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1501 32),(R (R Z5465 u42 42) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2467,(R (R Z6492 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3418,(R (R Z7577 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z941,Z4596,Z941,Z941⟩,⟨Z1803,Z5675,Z1803,Z1803⟩,⟨(R u124 Z2700 124),(R (R Z6880 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3683,(R Z7812 u47 47),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3745,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4660,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z5721,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z6932,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4133 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1186,(R (R (R Z5149 u42 42) u86 86) u106 106),Z1186,Z1186⟩,⟨(R u104 Z2065 104),Z5990,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 Z2897 104),(R Z7193 u31 31),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z541 u79 79),Z4282,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1372,Z5333,Z1372,Z1372⟩,⟨Z2325,Z6302,Z2325,Z2325⟩,⟨(R Z3180 u64 64),(R Z7435 u31 31),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4516 u42 42) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1601 u96 96),Z5528,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6626 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3533,(R Z7652 u31 31),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3792,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z4708,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),(R (R Z5763 u42 42) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,(R (R Z6991 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z332 u79 79),(R Z4162 u86 86),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1239 57),(R Z5181 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),Z6058,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),Z7253,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4332 u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1423,(R (R Z5377 u42 42) u106 106),Z1423,Z1423⟩,⟨Z2376,Z6374,Z2376,Z2376⟩,⟨Z3257,(R Z7483 u47 47),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4557 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5555,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2611,Z2611⟩,⟨Z3579,(R (R Z7729 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3835,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1097,(R Z5071 u86 86),Z1097,Z1097⟩,⟨(R u104 Z1961 104),(R (R Z5785 u42 42) u106 106),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2787 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4206,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1299,(R (R Z5248 u42 42) u106 106),Z1299,Z1299⟩,⟨Z2219,(R Z6134 u31 31),Z2219,Z2219⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7292 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4378,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1478,Z5423,Z1478,Z1478⟩,⟨Z2435,Z6450,Z2435,Z2435⟩,⟨Z3357,(R Z7528 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z899,(R (R Z4574 u42 42) u106 106),Z899,Z899⟩,⟨(R Z1764 u106 106),Z5586,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2672,Z6819,Z2672,Z2672⟩,⟨Z3633,(R (R Z7768 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3881,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R Z5108 u86 86),Z1161,Z1161⟩,⟨(R u104 Z2010 104),Z5848,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2836 117),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z436,Z4240,Z436,Z436⟩,⟨Z1330,Z5290,Z1330,Z1330⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6221 u47 47),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z7367 u31 31) u47 47),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z691 78),Z4418,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1507,(R (R Z5469 u42 42) u106 106),Z1507,Z1507⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R Z6532 u64 64) u128 128),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨Z3430,(R (R Z7587 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z952,Z4616,Z952,Z952⟩,⟨Z1814,Z5683,Z1814,Z1814⟩,⟨(R u124 Z2707 124),Z6902,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3718,Z7825,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4674,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z5736,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),Z6938,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4144 u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1197 32),(R (R (R Z5153 u42 42) u86 86) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u104 Z2070 104),Z6014,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z2907 u128 128),(R Z7199 u47 47),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z546,Z4296,Z546,Z546⟩,⟨Z1379,Z5339,Z1379,Z1379⟩,⟨Z2336,Z6318,Z2336,Z2336⟩,⟨Z3204,(R Z7444 u31 31),Z3204,Z3204⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4528,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u32 Z1617 32),Z5538,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2576,(R Z6642 u47 47),Z2576,Z2576⟩,⟨Z3539,(R (R Z7672 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3803,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),Z4718,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),(R (R Z5768 u42 42) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),(R Z7005 u31 31),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4174 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1254 57),(R Z5188 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),Z6086,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2939 121),(R (R Z7262 u31 31) u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4344,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 Z1435 124),Z5388,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u78 Z2383 78),(R (R Z6398 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3263 u123 123),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4561 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5562,Z1706,Z1706⟩,⟨Z2635,Z6719,Z2635,Z2635⟩,⟨Z3591,(R (R (R Z7740 u31 31) u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1102,(R Z5077 u86 86),Z1102,Z1102⟩,⟨(R u104 Z1965 104),Z5802,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2808 53),Z7053,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4214 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1310,Z5263,Z1310,Z1310⟩,⟨Z2228,Z6162,Z2228,Z2228⟩,⟨(R u121 Z2981 121),(R Z7298 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4384 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1485,(R (R Z5444 u42 42) u106 106),Z1485,Z1485⟩,⟨Z2444,(R Z6458 u31 31),Z2444,Z2444⟩,⟨Z3375,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z914,(R (R Z4583 u42 42) u106 106),Z914,Z914⟩,⟨Z1777,(R (R Z5663 u42 42) u106 106),Z1777,Z1777⟩,⟨Z2689,Z6844,Z2689,Z2689⟩,⟨Z3642,(R Z7789 u31 31),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3885,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1166,(R Z5114 u86 86),Z1166,Z1166⟩,⟨Z2014,Z5856,Z2014,Z2014⟩,⟨(R u117 Z2846 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z467 78),Z4252,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1337,Z5302,Z1337,Z1337⟩,⟨(R u124 Z2278 124),(R (R Z6232 u64 64) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3105,(R Z7392 u47 47),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4475 u42 42) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1515 32),Z5476,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u104 Z2485 104),Z6550,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3467,(R (R (R Z7604 u31 31) u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z961,Z4626,Z961,Z961⟩,⟨Z1818,Z5689,Z1818,Z1818⟩,⟨(R u53 Z2721 53),Z6909,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3725,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36038 ok36038)
