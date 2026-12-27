import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29699 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3260753) (lf 90119) (lf 90119)) (node (lf 12416524455) (lf 136351119769646) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 6493992582353198022670) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 1153018272770555942) (lf 15906676941) (lf 15906676941))) (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 25841409253391) (lf 139651667968076) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206673) (lf 936838887815544852) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056518695862450) (lf 855787289467928636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 12482723847) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319140) (lf 138003608715290) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555817037) (lf 855766398747000854) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020088513050675216444) (lf 17181687896) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551816850933027127310) (lf 1035947770123173978) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 16980091053) (lf 7010555458514021908492) (lf 16980091053) (lf 16980091053)) (node (lf 135805189808295) (lf 1153022670414479392) (lf 135805189808295) (lf 135805189808295)) (lf 3277083))) (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 9297996781644673400884) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 828740402936217614) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 122056931475494) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 245765) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 125358956118106) (lf 105015105872015) (lf 105015105872015)) (node (lf 1720516) (lf 104459779162132) (lf 1720516) (lf 1720516)) (node (lf 16443547829) (lf 140752388063292) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642899) (lf 14362001413) (lf 14429642899) (lf 14429642899)) (node (lf 855785096216887446) (lf 882808887701962812) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1843297) (lf 6493974574551758274586) (lf 1843297) (lf 1843297)) (lf 140204310257855)) (node (node (lf 11476967587) (lf 12080021534) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 76971988680716) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 7674737335355692335136) (lf 136904835916005) (lf 136904835916005)) (lf 3227943))) (node (node (node (lf 122887) (lf 3457383) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651620) (lf 9150503893848021368884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 936861435992506508) (lf 8560181040999756775438) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15638077617) (lf 1153030368069730352) (lf 15638077617) (lf 15638077617))) (node (node (lf 43432789811215) (lf 139646432690183) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702701) (lf 139653412798566) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 7231817313704694988822) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 140750239793214) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165808427158) (lf 16643981317) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622825) (lf 16846143580) (lf 16711622825) (lf 16711622825)) (node (lf 140752589553824) (lf 999903581216161818) (lf 140752589553824) (lf 140752589553824)) (lf 3195139)) (node (node (lf 125905692598437) (lf 7527082324569524437036) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 6936651389728249266190) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007727) (lf 1044957170078908448) (lf 1007727) (lf 1007727)) (lf 3277113))) (node (node (node (lf 598057) (lf 3252619) (lf 598057) (lf 598057)) (node (lf 103915460010125) (lf 1135009369000886330) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 828744798566531092) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 1153024871048380472) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 1008901983103090734) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 9298276032309361573990) (lf 1466531) (lf 1466531)) (node (lf 103972048137830297584074776) (lf 1153009475603660822) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521933496) (lf 140750776631366) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10738679948) (lf 119855827861582) (lf 10738679948) (lf 10738679948)) (node (lf 9224227824150619963546) (lf 76971988123660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134705812644005) (lf 6936714450018637217824) (lf 134705812644005) (lf 134705812644005)) (lf 3260685)) (node (node (lf 15503515811) (lf 9371864818334892130348) (lf 15503515811) (lf 15503515811)) (node (lf 5973286983) (lf 693632414114856974) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 999903581887250468) (lf 2056395) (lf 2056395)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 1035923578652573742) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 999889286759481358) (lf 6107521035) (lf 6107521035)) (node (lf 15906480301) (lf 1153022670817132582) (lf 15906480301) (lf 15906480301))) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 15301640270) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107586627) (lf 96763197653012) (lf 6107586627) (lf 6107586627)) (node (lf 8121131061) (lf 1153029269363392572) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013756563) (lf 963872583899070522) (lf 12013756563) (lf 12013756563)) (node (lf 12416606359) (lf 140754333990944) (lf 12416606359) (lf 12416606359)) (node (lf 1567305453124927564) (lf 999906879482658838) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 9445872513900345131196) (lf 140753059430504) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53328528793617) (lf 1035951068658057312) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823216705583) (lf 1153022669072302092) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870067985174806694) (lf 846764697050382368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178785))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 119858847760436) (lf 12550791339) (lf 12550791339)) (node (lf 51132458639373) (lf 846754801445732366) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040927409) (lf 828759094633889840) (lf 16040927409) (lf 16040927409))) (node (node (lf 9887797121270128132100) (lf 112159246352414) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1999044) (lf 140750776483860) (lf 1999044) (lf 1999044)) (node (lf 8121147495) (lf 999907981678657598) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797335) (lf 14630821978) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287171734) (lf 103360737542204) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332287299617) (lf 7305631313796454940698) (lf 53332287299617) (lf 53332287299617)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 14362001438) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 140746884349964) (lf 14161633475) (lf 14161633475)) (node (lf 16712016101) (lf 1153030366995988512) (lf 16712016101) (lf 16712016101)) (lf 3457325))) (node (node (node (lf 1171591) (lf 3309929) (lf 1171591) (lf 1171591)) (node (lf 97318390292645) (lf 9371972909123995729972) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027648652) (lf 999913476015652878) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1071986469257216176) (lf 1153035865627951152) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 783705509597364358) (lf 11543085063) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879686289) (lf 9298140910026889052236) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568553951382) (lf 1153006177068728342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 1153030369411907652) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10404224882845061103626) (lf 16912523388) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1531963) (lf 140754334580840) (lf 1531963) (lf 1531963)) (node (lf 811043) (lf 999913476820959258) (lf 811043) (lf 811043)) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 112161729380396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687948871) (lf 7674521152677973508110) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 792723700545093668) (lf 811051) (lf 811051)) (lf 3391803))) (node (node (node (lf 1253511) (lf 3449251) (lf 1253511) (lf 1253511)) (node (lf 6936768500368374268044) (lf 8412724206189379584058) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 936833390257324052) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056437) (lf 1153025970560024632) (lf 2056437) (lf 2056437))) (node (node (lf 10805715087) (lf 1144009971924451374) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 855762001170251790) (lf 1482805) (lf 1482805)) (node (lf 12765696388745191374922) (lf 1153012774138593302) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1007675) (lf 1153049061244076102) (lf 1007675) (lf 1007675))) (node (node (lf 12617777292) (lf 136348502523982) (lf 12617777292) (lf 12617777292)) (node (lf 33539064504365) (lf 7305586270103599759372) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 999890387479085088) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244303)) (node (node (lf 2751782949) (lf 9298167914032467279916) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 6789122473134578204686) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 999913477492047908) (lf 1941613) (lf 1941613)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 9150566940944269787182) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 747675609643401230) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 855775194840023078) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403029131) (lf 9060335621) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 17046683726) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728707) (lf 101160975794196) (lf 1728707) (lf 1728707)) (node (lf 16980582645) (lf 999913479102660668) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836929063844724740) (lf 13690830853) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416508055) (lf 122056931565606) (lf 12416508055) (lf 12416508055)) (node (lf 140202833862871) (lf 1153035863883120662) (lf 140202833862871) (lf 140202833862871)) (lf 2089087)) (node (node (lf 1297089471455674384) (lf 1117018059967332359) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 17114325179) (lf 855760900920426508) (lf 17114325179) (lf 17114325179)) (node (lf 66527500755017) (lf 7674701306558673305632) (lf 66527500755017) (lf 66527500755017)) (lf 3293473))) (node (node (node (lf 106501) (lf 3514795) (lf 106501) (lf 106501)) (node (lf 6862972516324592599178) (lf 136351522422836) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939107644646129676) (lf 7674701296663068655630) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248919785) (lf 846773493143404592) (lf 17248919785) (lf 17248919785))) (node (node (lf 13758472331) (lf 119855827861534) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959233624260750) (lf 138553498501216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 14898888724) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986798679) (lf 999913479236878398) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 15033171975) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119897) (lf 140754334236734) (lf 66524279119897) (lf 66524279119897)) (node (lf 141302345490641) (lf 999889287564787738) (lf 141302345490641) (lf 141302345490641)) (lf 141304358969569)) (node (node (lf 88255274378863047984037892) (lf 15435874334) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 855761998686879758) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016073) (lf 1153035864554209312) (lf 16712016073) (lf 16712016073)) (lf 3522863))) (node (node (node (lf 139271) (lf 3457387) (lf 139271) (lf 139271)) (node (lf 95119232770189) (lf 119859250413626) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 140747018534926) (lf 43435743043599) (lf 43435743043599)) (node (lf 974965) (lf 122057602596912) (lf 974965) (lf 974965))) (node (node (lf 1187857) (lf 1026915279751708679) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 1135043453861691470) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348809) (lf 7010483406417541988374) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775456441) (lf 140752388128836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 17046741118) (lf 12550627467) (lf 12550627467)) (node (lf 94905178115550791936065562) (lf 6493893502061884063756) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859747) (lf 122056126201882) (lf 1859747) (lf 1859747)) (lf 3211529)) (node (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 8559964868217642598414) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056429) (lf 828752497564123172) (lf 2056429) (lf 2056429)) (lf 3522875))) (node (node (node (lf 1384581) (lf 3219847) (lf 1384581) (lf 1384581)) (node (lf 8707709974640019669132) (lf 13690847308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502259728) (lf 828750296124751892) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056439) (lf 936849883737489464) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 12080701492) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 140752723230734) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696388194831515674) (lf 828744800982728726) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056379) (lf 122059750080592) (lf 2056379) (lf 2056379))) (node (node (lf 18144022421519) (lf 1008923973335646294) (lf 18144022421519) (lf 18144022421519)) (node (lf 1423171021246464044) (lf 7010483400919983849484) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1892455) (lf 792721501521838112) (lf 1892455) (lf 1892455)) (lf 3277077)) (node (node (lf 3288670245) (lf 102266258800686) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 7305631307199385174030) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 1044925280483508260) (lf 8389501005) (lf 8389501005)) (lf 3408207)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 3154468899) (lf 9298276001523035996206) (lf 3154468899) (lf 3154468899)) (node (lf 44535388921869) (lf 7674638246268285353998) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958119) (lf 999907980068044838) (lf 1958119) (lf 1958119))) (node (node (lf 11476787339) (lf 98959536406535) (lf 11476787339) (lf 11476787339)) (node (lf 131404458762415) (lf 136353804124246) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 103359999082516) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 140750105542716) (lf 16980549861) (lf 16980549861))) (node (node (lf 10256524826167014998022) (lf 638981) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819161239) (lf 140754334122032) (lf 12819161239) (lf 12819161239)) (node (lf 1144037465621479638) (lf 140747555438614) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 1720444884832075838)) (node (node (lf 15100813457) (lf 1135033558995271782) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 999907978323214348) (lf 1597507) (lf 1597507)) (node (lf 108807751456828358694338600) (lf 8560145022098342395936) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260709))) (node (node (node (lf 1155205) (lf 3457381) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 8043699249423435006004) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1153025967741452302) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919729) (lf 999903582692556848) (lf 17248919729) (lf 17248919729))) (node (node (lf 13758734477) (lf 136348502523934) (lf 13758734477) (lf 13758734477)) (node (lf 11215841098488869093392) (lf 138553766936676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419007622332438) (lf 5903651740395191353366) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040055) (lf 1044939574134636606) (lf 2040055) (lf 2040055))) (node (node (lf 5973155865) (lf 15301927012) (lf 5973155865) (lf 5973155865)) (node (lf 1405189058262794264) (lf 140754334384208) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 140752589668560) (lf 999900282681229338) (lf 140752589668560) (lf 140752589668560)) (lf 17249050849)) (node (node (lf 99517413499043) (lf 1135019264605519902) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543875) (lf 5682272792713718054926) (lf 15369543875) (lf 15369543875)) (node (lf 893027) (lf 140748226494496) (lf 893027) (lf 893027)) (lf 3309873))) (node (node (node (lf 204817) (lf 3359091) (lf 204817) (lf 204817)) (node (lf 130304007577765) (lf 136351925076026) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920481182758551566) (lf 1044957168870948878) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974947) (lf 7010609525898806263864) (lf 974947) (lf 974947))) (node (node (lf 5435957263) (lf 11678048302) (lf 5435957263) (lf 5435957263)) (node (lf 12550840499) (lf 9150612001129799385178) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 720658409657204758) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185273) (lf 8560226107782356140102) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805797005) (lf 1008918473160097799) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276715) (lf 639588118806249484) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678076773038304280612) (lf 140752387784730) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326217)) (node (node (lf 11342766243) (lf 138550008840236) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575395639430) (lf 6789095451536813932558) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958091) (lf 999902482375606308) (lf 1958091) (lf 1958091)) (lf 3350935))) (node (node (node (lf 1646737) (lf 3441021) (lf 1646737) (lf 1646737)) (node (lf 34637904994343) (lf 125358016593996) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206733) (lf 87967104499732) (lf 15101206733) (lf 15101206733)) (node (lf 2056371) (lf 122058139467832) (lf 2056371) (lf 2056371))) (node (node (lf 14027202705) (lf 1035926879402246196) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447589) (lf 124809469149206) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126021967331868826) (lf 846759199492243478) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329235005) (lf 1153049061915164752) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 34636696870935) (lf 1135024762902249558) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107373) (lf 1153009474932572172) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563297027211302) (lf 7010591498306157215776) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211543)) (node (node (lf 7046832169) (lf 119858445107246) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 999887087736193038) (lf 15638012101) (lf 15638012101)) (node (lf 2072813) (lf 6789194543922755797030) (lf 2072813) (lf 2072813)) (lf 3539279))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 138550143057966) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 6936714440123032567822) (lf 6107537483) (lf 6107537483)) (node (lf 15906676909) (lf 828753597075750950) (lf 15906676909) (lf 15906676909))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 34637770743823) (lf 14362001486) (lf 34637770743823) (lf 34637770743823)) (node (lf 1008921229187940496) (lf 90166127788052) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 999903583497863228) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675319574692) (lf 846764697520144416) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725987057755) (lf 999903580947726358) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050138345532) (lf 127558247841884) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551816850382935736334) (lf 1135026961925505114) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1135011022429913260) (lf 1153018271025725452) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394310) (lf 7010609512704666730528) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408159))) (node (node (node (lf 1204363) (lf 3244381) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 112162266251316) (lf 12550774955) (lf 12550774955)) (node (lf 59929625501773) (lf 999900281875922958) (lf 59929625501773) (lf 59929625501773)) (node (lf 17114718383) (lf 122056931508262) (lf 17114718383) (lf 17114718383))) (node (node (lf 42334217707533) (lf 1089566) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 126458467762266) (lf 131403384938639) (lf 131403384938639)) (node (lf 1999058) (lf 122058541875220) (lf 1999058) (lf 1999058)) (node (lf 2007221) (lf 1153049060572987452) (lf 2007221) (lf 2007221))) (node (node (lf 963853893275631750) (lf 14362001415) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107989974287270054) (lf 891816086956720188) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332555800657) (lf 6789122479731647971354) (lf 53332555800657) (lf 53332555800657)) (lf 9445881521099734106334)) (node (node (lf 12013838499) (lf 12482723870) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 122055186645004) (lf 14161584323) (lf 14161584323)) (node (lf 16712016103) (lf 891800693055733792) (lf 16712016103) (lf 16712016103)) (lf 3309863))) (node (node (node (lf 188423) (lf 3506535) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 9298077846437966217268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 1153030365788028942) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248690353) (lf 936845485422542896) (lf 17248690353) (lf 17248690353))) (node (node (lf 43433863667727) (lf 139647037456414) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702697) (lf 138555109113976) (lf 11879702697) (lf 11879702697)) (node (lf 135804116066455) (lf 7305604289999667413014) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023655) (lf 1044957172092174398) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 16643981319) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 138004279394396) (lf 16711622809) (lf 16711622809)) (node (lf 827491) (lf 1153025968546758682) (lf 827491) (lf 827491)) (lf 3260675)) (node (node (lf 125906229469349) (lf 8264952087519248678956) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 7010438366023221690382) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 140752387833888) (lf 909387) (lf 909387)) (lf 3309881))) (node (node (node (lf 79791760605869320014184452) (lf 3375481) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884133) (lf 8412697184591615311930) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523155985) (lf 855766396733407252) (lf 44535523155985) (lf 44535523155985)) (node (lf 679987) (lf 7674701319752812838968) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 1026916381612605486) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 138001326563388) (lf 1466515) (lf 1466515)) (node (lf 12691900407449987383320) (lf 738672808435154966) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1024123) (lf 122059078991942) (lf 1024123) (lf 1024123))) (node (node (lf 12617777306) (lf 123154362794062) (lf 12617777306) (lf 12617777306)) (node (lf 9224218816401005428890) (lf 122055186087948) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474179749) (lf 7010501426313609642016) (lf 128108474179749) (lf 128108474179749)) (lf 3326221)) (node (node (lf 15503581351) (lf 1135001672419491884) (lf 15503581351) (lf 15503581351)) (node (lf 7047028807) (lf 999883789201260558) (lf 7047028807) (lf 7047028807)) (node (lf 2056363) (lf 999907979933827108) (lf 2056363) (lf 2056363)) (lf 3260741)))) (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 1116988373153202222) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 8560027918612425900046) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 846767995585265702) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 97318524510375) (lf 15435874382) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107586579) (lf 140749299908628) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 1153030368875036732) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 1026922978682372154) (lf 14161240211) (lf 14161240211)) (node (lf 12819308711) (lf 846766896543399972) (lf 12819308711) (lf 12819308711)) (node (lf 1567320846489067596) (lf 999907978994302998) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 1153060609606975676)) (node (node (lf 1297054836638023696) (lf 1135030259721961479) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216705567) (lf 1153024868095590412) (lf 69823216705567) (lf 69823216705567)) (node (lf 1908841) (lf 999902482107170848) (lf 1908841) (lf 1908841)) (lf 3211553))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 123157382692916) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 999902480899211278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17248936145) (lf 8560118009296671146032) (lf 17248936145) (lf 17248936145))) (node (node (lf 9887797121270329483268) (lf 117653515780103) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781442908838841073806) (lf 125359358771296) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 114355383959572) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1153030369009254462) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410071) (lf 14630469639) (lf 3825410071) (lf 3825410071)) (node (lf 1107989973884518550) (lf 1044938474623098940) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1585320401323098192) (lf 720660608948895770) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 17249067261)) (node (node (lf 29140078338083) (lf 14630469662) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 140752387670028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638241481) (lf 936836689329520672) (lf 15638241481) (lf 15638241481)) (lf 3408175))) (node (node (node (lf 1237127) (lf 3342697) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 112162668904506) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523139655) (lf 1153035863346249742) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153052362329948336) (lf 96763197980720) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 79174434898054) (lf 11543830572) (lf 79174434898054) (lf 79174434898054)) (node (lf 797232803100295312) (lf 1035947767908483150) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108003719927611542) (lf 6493974572352735019030) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496543863466164312) (lf 1153035866970128452) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10404368998033136959498) (lf 16912449543) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 94905178124558541550665770) (lf 5534662810227242549260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876195) (lf 1153035864151556122) (lf 1876195) (lf 1876195)) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 11543363628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 675618015336906766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 1153018272636338212) (lf 614443) (lf 614443)) (lf 3440955))) (node (node (node (lf 1384583) (lf 3473785) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486564) (lf 9298167921729048674362) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396644407632502292552) (lf 84668569567252) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2007267) (lf 1153029269094957112) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 12080021509) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286643) (lf 78071970103310) (lf 33538930286643) (lf 33538930286643)) (node (lf 12765696388745191374874) (lf 792716003963699222) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2072827) (lf 122059750047824) (lf 2072827) (lf 2072827))) (node (node (lf 18144022454295) (lf 138547525812302) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860085) (lf 999881590043754508) (lf 68723570860085) (lf 68723570860085)) (node (lf 8707908163813707907236) (lf 6789194540624220913696) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178773)) (node (node (lf 3288670247) (lf 9298194935630231552044) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 6936696425724523053070) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 90166128214052) (lf 8389501029) (lf 8389501029)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3293529) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 9298140893534214635566) (lf 3154485291) (lf 3154485291)) (node (lf 14698504331) (lf 999890386271125518) (lf 14698504331) (lf 14698504331)) (node (lf 8523735119) (lf 999903582021468198) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476770955) (lf 117656804573189) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 119861129461846) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 101161244229652) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 1153035866433257532) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243022085866012676) (lf 13691297868) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16577405079) (lf 138003608813606) (lf 16577405079) (lf 16577405079)) (node (lf 140202699612375) (lf 1044917583902081046) (lf 140202699612375) (lf 140202699612375)) (lf 1720444884832141422)) (node (node (lf 10625756950164884619280) (lf 1117018060974129252) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866543) (lf 855760901188861964) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500754985) (lf 855771896036704288) (lf 66527500754985) (lf 66527500754985)) (lf 3326241))) (node (node (node (lf 172037) (lf 3375461) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 855762000700489742) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906709713) (lf 999902483180912688) (lf 15906709713) (lf 15906709713))) (node (node (lf 112711552835723) (lf 123154362794014) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788998) (lf 14898921492) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114800375) (lf 1153035866567475262) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893717) (lf 15033491552) (lf 5972893717) (lf 5972893717)) (node (lf 1405154423310975000) (lf 138003609075782) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123710025113761) (lf 999890387076431898) (lf 123710025113761) (lf 123710025113761)) (lf 17249067233)) (node (node (lf 88255274414891845003001860) (lf 16643981342) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940561512800755716) (lf 78071499751438) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16712016041) (lf 87967104958496) (lf 16712016041) (lf 16712016041)) (lf 3211569))) (node (node (node (lf 204807) (lf 3506539) (lf 204807) (lf 204807)) (node (lf 103915460059277) (lf 123157785346106) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028197523471) (lf 122055320895502) (lf 61028197523471) (lf 61028197523471)) (node (lf 958563) (lf 140749300269104) (lf 958563) (lf 958563))) (node (node (lf 1140973581) (lf 1035922481355735084) (lf 1140973581) (lf 1140973581)) (node (lf 3959840803) (lf 1144052852273938510) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769431) (lf 7231844335302459260950) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283625) (lf 1153049061109858372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111115) (lf 17046683655) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 6936615359831718608908) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 1044919782925369370) (lf 1876069) (lf 1876069)) (lf 3227913)) (node (node (lf 10846892702916925472774) (lf 125355869110316) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1035937878814244998) (lf 1153003977508569102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941707) (lf 7010609514903689986084) (lf 1941707) (lf 1941707)) (lf 3195197))) (node (node (node (lf 1646725) (lf 3375485) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488437388) (lf 117661435084876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396644407632368042000) (lf 846764694902669332) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023635) (lf 999913478834225208) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 98965106835508) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 140754333843470) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245066907) (lf 999900282412793878) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 1044949469739319376) (lf 2072701) (lf 2072701))) (node (node (lf 34636831121431) (lf 1026938371845161046) (lf 34636831121431) (lf 34636831121431)) (node (lf 1423205656064114740) (lf 7674566187574735667212) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 57731273252903) (lf 999895885037305888) (lf 57731273252903) (lf 57731273252903)) (lf 3293461)) (node (node (lf 3825541157) (lf 112161863598126) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 7674566188674247294990) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 140748494962724) (lf 8389500973) (lf 8389500973)) (lf 3440975)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 9372080992216517935150) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688581) (lf 792711605917188110) (lf 51132458688581) (lf 51132458688581)) (node (lf 2089199) (lf 1153030367398641702) (lf 2089199) (lf 2089199))) (node (node (lf 13624270987) (lf 98965106622494) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 138552827412566) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569923) (lf 103360267517972) (lf 14698569923) (lf 14698569923)) (node (lf 2072821) (lf 122058407903292) (lf 2072821) (lf 2072821))) (node (node (lf 84023517438318590189256710) (lf 1089614) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16577454247) (lf 846777891659677752) (lf 16577454247) (lf 16577454247)) (node (lf 139653010940122) (lf 1044957169407819798) (lf 139653010940122) (lf 139653010940122)) (lf 14093884496544902529086)) (node (node (lf 123156108083344) (lf 1144052852877934716) (lf 123156108083344) (lf 123156108083344)) (node (lf 4765294659) (lf 1153030365653811212) (lf 4765294659) (lf 4765294659)) (node (lf 13282196222757367775272) (lf 1153025968949411872) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3309861))) (node (node (node (lf 1351813) (lf 3359079) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 8265060178308352278580) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 1153029266276384782) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906513073) (lf 1153025970023153712) (lf 15906513073) (lf 15906513073))) (node (node (lf 7527046280383705464964) (lf 138546786844679) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369121227842846736) (lf 139653278580836) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122609976631447) (lf 6493947550754970746902) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783975) (lf 140750239760446) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780631) (lf 15435874309) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 16845078616) (lf 12416622761) (lf 12416622761)) (node (lf 123709957996704) (lf 846761398515499034) (lf 123709957996704) (lf 123709957996704)) (lf 17249018081)) (node (node (lf 125905692565667) (lf 1117010363385823262) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758963909) (lf 5903633721598635327502) (lf 13758963909) (lf 13758963909)) (node (lf 893003) (lf 122056528855072) (lf 893003) (lf 893003)) (lf 3424565))) (node (node (node (lf 335889) (lf 3391859) (lf 335889) (lf 335889)) (node (lf 103915728511117) (lf 138550948364346) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920480632667160590) (lf 140752387686414) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974931) (lf 7674692312553558081592) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 918829990555516974) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 9150621008329054142554) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 720658409925640214) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315284712) (lf 1153035867104346182) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12684894363) (lf 1026932871938015239) (lf 12684894363) (lf 12684894363)) (node (lf 105015911211163) (lf 639588119074684940) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598382910851810972958756) (lf 1153049058291286042) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3178765)) (node (node (lf 11745435815) (lf 139649520484396) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 7010456380421731205134) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 1153024869706203172) (lf 1958059) (lf 1958059)) (lf 3547567))) (node (node (node (lf 1384601) (lf 3473789) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 126457528238156) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556881) (lf 122056528363540) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 1044936275599786040) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 1116991671687872519) (lf 1204243) (lf 1204243)) (node (lf 846777897163571364) (lf 138003608682518) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1126021967331803290) (lf 999902481436082198) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68726792364093) (lf 14898921560) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 34636696870927) (lf 1008926172358901850) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091067) (lf 738667310877016076) (lf 16980091067) (lf 16980091067)) (node (lf 131407277777063) (lf 828750298272432160) (lf 131407277777063) (lf 131407277777063)) (lf 3277079)) (node (node (lf 7046897705) (lf 123156980039726) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 8560009904213916385294) (lf 15638077641) (lf 15638077641)) (node (lf 1941709) (lf 792724800056721446) (lf 1941709) (lf 1941709)) (lf 3178833))))) (node (node (node (node (node (lf 286727) (lf 3408215) (lf 286727) (lf 286727)) (node (lf 11879653541) (lf 139649654702126) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 7305649321597894688782) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 999900283486535718) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 14630469710) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 122056796831764) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 8560145037491505184828) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 918836587625283642) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675520925860) (lf 137999447457824) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 68725718605901) (lf 8560145016600784257046) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 17181687900) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1318945) (lf 1144034160575987719) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 7010591487311040937996) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 7674692299359418548256) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490079))) (node (node (node (lf 1335435) (lf 3277149) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 12080234548) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 1153022669206519822) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248936169) (lf 140748629180454) (lf 17248936169) (lf 17248936169))) (node (node (lf 9887652990688889487364) (lf 245767) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131404458745999) (lf 136354072559706) (lf 131404458745999) (lf 131404458745999)) (node (lf 16376283332) (lf 140750239547412) (lf 16376283332) (lf 16376283332)) (node (lf 2023543) (lf 999906882167013438) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 14362402902) (lf 1253401) (lf 1253401)) (node (lf 1107989974287270038) (lf 936852083230507068) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332555800609) (lf 7010483408616565243930) (lf 53332555800609) (lf 53332555800609)) (lf 9445881521099734106302)) (node (node (lf 11476983971) (lf 13690830878) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 140746884317196) (lf 13624729795) (lf 13624729795)) (node (lf 15638257865) (lf 999907979665391648) (lf 15638257865) (lf 15638257865)) (lf 3326247))) (node (node (node (lf 319495) (lf 3211625) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 1135006070466002996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062963875027697804) (lf 936826793724870670) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1153052362330144976) (lf 936845485690978352) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 81604190059559036492267526) (lf 11543085061) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879702673) (lf 139654620758136) (lf 11879702673) (lf 11879702673)) (node (lf 1108007568553951430) (lf 693636812161368086) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023639) (lf 140752388079678) (lf 2023639) (lf 2023639))) (node (node (lf 50029859659795) (lf 16644104312) (lf 50029859659795) (lf 50029859659795)) (node (lf 136901614280857) (lf 17181687907) (lf 136901614280857) (lf 136901614280857)) (node (lf 843875) (lf 999907979262738458) (lf 843875) (lf 843875)) (lf 3326211)) (node (node (lf 125906229502117) (lf 102266124582956) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151028807) (lf 7231799294908138962958) (lf 56630151028807) (lf 56630151028807)) (node (lf 909355) (lf 1153049058693939232) (lf 909355) (lf 909355)) (lf 3326265))) (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 9150566947541339553850) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 82469277843476) (lf 53331750412361) (lf 53331750412361)) (node (lf 111830139851395718072385586) (lf 855785090444673080) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 1035923580867362862) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 846753702403866636) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 999889287296352278) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 140750776664134) (lf 1040507) (lf 1040507))) (node (node (lf 103364831690892) (lf 125353386082382) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224227823600260169882) (lf 140746883760140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705543946405) (lf 738678305993293856) (lf 134705543946405) (lf 134705543946405)) (lf 3162383)) (node (node (lf 8486285992611741450374) (lf 9298122878036193493036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 1153006176531857422) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 1153030367264423972) (lf 1663147) (lf 1663147)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3211609) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 1135002771931119662) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 1153011674090078222) (lf 14698520779) (lf 14698520779)) (node (lf 8523735143) (lf 999902482509824038) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812062219) (lf 3539327) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155307) (lf 16643981390) (lf 105015240155307) (lf 105015240155307)) (node (lf 1761491) (lf 855785088431357972) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 936852082492309564) (lf 8389566517) (lf 8389566517))) (node (node (lf 945853788618670227) (lf 1035930177937129530) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819308695) (lf 124805576359972) (lf 12819308695) (lf 12819308695)) (node (lf 123710025195735) (lf 1153030366324899862) (lf 123710025195735) (lf 123710025195735)) (lf 1153060609606910140)) (node (node (lf 10625756950164884619280) (lf 1144037459110920199) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216607263) (lf 7231979437793722482700) (lf 69823216607263) (lf 69823216607263)) (node (lf 66527500755045) (lf 8560136014899087638560) (lf 66527500755045) (lf 66527500755045)) (lf 3244321))) (node (node (node (lf 1597603) (lf 3408225) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 125356405981236) (lf 12550758563) (lf 12550758563)) (node (lf 100344827885064449117683724) (lf 8560136005003482988558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17248936113) (lf 1153022671488221232) (lf 17248936113) (lf 17248936113))) (node (node (lf 9731940491) (lf 117656804573214) (lf 9731940491) (lf 9731940491)) (node (lf 8781505959783715651726) (lf 126458870415456) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 122059749982228) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 936853182003937342) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 14630838362) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 140754334220348) (lf 1515577) (lf 1515577)) (node (lf 1585320401323098144) (lf 999887088541499418) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 141304359002337)) (node (node (lf 55528894341157) (lf 15033171998) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 675618010907705358) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 936836689597956128) (lf 15638241449) (lf 15638241449)) (lf 3457327))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 12482887738) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523139599) (lf 78071500308494) (lf 44535523139599) (lf 44535523139599)) (node (lf 1153052362061512880) (lf 122057602564144) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 95667176464518) (lf 918828887084204039) (lf 95667176464518) (lf 95667176464518)) (node (lf 1466419) (lf 1135026961187029070) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 6789122477532624715798) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872496543863466164280) (lf 107758314258500) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 16912539772) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 5903597691702104670220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892579) (lf 84668570075162) (lf 1892579) (lf 1892579)) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 117659287601196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 675618015605342222) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133264657432618) (lf 7010591500505180471332) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473723))) (node (node (node (lf 1646727) (lf 3506553) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 9371972912422530613306) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 122056125661204) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 999907981276004408) (lf 2007251) (lf 2007251))) (node (node (lf 14026940559) (lf 12080685108) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286629) (lf 137998239498254) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696388745191309338) (lf 999895884366217238) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2089211) (lf 1044949469739286608) (lf 2089211) (lf 2089211))) (node (node (lf 18144022454287) (lf 139647037456462) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860077) (lf 1153003977374351372) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003056068993060733092) (lf 7674638256163890004000) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195157)) (node (node (lf 3825541159) (lf 9298276000423524368428) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 7010483402019495477262) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 122056797257764) (lf 7315693645) (lf 7315693645)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 3020251171) (lf 8412724199592309817390) (lf 3020251171) (lf 3020251171)) (node (lf 981896882577490058) (lf 1153012773601722382) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735087) (lf 999906880556400678) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624254603) (lf 125353386082309) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 123159664394326) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 855787287454646292) (lf 14698602707) (lf 14698602707)) (node (lf 2040053) (lf 103360267747388) (lf 2040053) (lf 2040053))) (node (node (lf 1243022086067363844) (lf 13690830855) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12819259543) (lf 140754334040102) (lf 12819259543) (lf 12819259543)) (node (lf 1144037465621479638) (lf 140747555405846) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 14093884496544902529086)) (node (node (lf 1297089471455625232) (lf 1135032459483644004) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325167) (lf 999903580276637708) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738601) (lf 855771896305139744) (lf 66527500738601) (lf 66527500738601)) (lf 3195173))) (node (node (node (lf 303109) (lf 3391845) (lf 303109) (lf 303109)) (node (lf 33538124898341) (lf 139650057355316) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082829) (lf 999903580410855438) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906709681) (lf 1153024870511509552) (lf 15906709681) (lf 15906709681))) (node (node (lf 11611021453) (lf 126450682544135) (lf 11611021453) (lf 11611021453)) (node (lf 26941189365777) (lf 126459138850916) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104419557713788950) (lf 17180622868) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130791) (lf 104459779375166) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825475609) (lf 15301640197) (lf 3825475609) (lf 3825475609)) (node (lf 1405189058262892568) (lf 140754334302278) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 141302345490593) (lf 1153018271965249562) (lf 141302345490593) (lf 141302345490593)) (lf 17249050873)) (node (node (lf 95119098552483) (lf 16912449566) (lf 95119098552483) (lf 95119098552483)) (node (lf 13490495683) (lf 122055320305678) (lf 13490495683) (lf 13490495683)) (node (lf 9150634525732254580904) (lf 122056528822304) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244337))) (node (node (node (lf 335879) (lf 3285391) (lf 335879) (lf 335879)) (node (lf 103915728511141) (lf 125356808634426) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920481182758551622) (lf 1044913185855602702) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958547) (lf 140752387964976) (lf 958547) (lf 958547))) (node (node (lf 2214731791) (lf 11678031918) (lf 2214731791) (lf 2214731791)) (node (lf 3959840787) (lf 9371972927815693402198) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882121) (lf 7305631311597431685142) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956283577) (lf 936857580050448454) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698373275) (lf 17046757502) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559963) (lf 7010402336126691033100) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 140747823874074) (lf 57731139018789) (lf 57731139018789)) (lf 3260681)) (node (node (lf 10847144904496058220550) (lf 126455380754476) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466154191170060422) (lf 5903651735997144842254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 7674692301558441803812) (lf 1941675) (lf 1941675)) (lf 3309885))) (node (node (node (lf 1253521) (lf 3391869) (lf 1253521) (lf 1253521)) (node (lf 1433647) (lf 119860458373196) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 855771894291628052) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 1153035866164822072) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 963869285364187188) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 103360737280020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610245001371) (lf 1153022669743390742) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727329366109) (lf 140751447752784) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 34636831121423) (lf 1035945571099918422) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665325) (lf 720652912099065868) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798918) (lf 1153018272367902752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326229)) (node (node (lf 7046766629) (lf 11677581358) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 720654011610693646) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 140752387866660) (lf 7315497005) (lf 7315497005)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 3154468875) (lf 102266661453876) (lf 3154468875) (lf 3154468875)) (node (lf 51132458688525) (lf 1153018271159943182) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958063) (lf 999913477626265638) (lf 1958063) (lf 1958063))) (node (node (lf 11476885643) (lf 102258473943047) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 139652339056726) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 140750105313300) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 1044938474623041596) (lf 16980549813) (lf 16980549813))) (node (node (lf 10256777027746147745798) (lf 638983) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454231) (lf 138001058070584) (lf 16577454231) (lf 16577454231)) (node (lf 139653010940118) (lf 140752387751958) (lf 139653010940118) (lf 139653010940118)) (lf 141304358953183)) (node (node (lf 2617548835) (lf 11543085086) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 999913475881435148) (lf 5570617411) (lf 5570617411)) (node (lf 13282196222757233557544) (lf 882793493800976416) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3162407))) (node (node (node (lf 1613957) (lf 3408231) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 8412634130898297126964) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 891790797719519246) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248886993) (lf 1153029268558086192) (lf 17248886993) (lf 17248886993))) (node (node (lf 1171471) (lf 138547525812254) (lf 1171471) (lf 1171471)) (node (lf 1369121227708629008) (lf 136354877866086) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 118211661586583) (lf 6789095455934860443670) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 122058542121022) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393367) (lf 15436128358) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 16846143576) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668512) (lf 1153024869035114522) (lf 140752589668512) (lf 140752589668512)) (lf 1157564759124410592)) (node (node (lf 125906229436579) (lf 95669054717996) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369576645) (lf 6493929531958414721038) (lf 15369576645) (lf 15369576645)) (node (lf 892971) (lf 1044923081460252704) (lf 892971) (lf 892971)) (lf 3211577))) (node (node (node (lf 598033) (lf 3424627) (lf 598033) (lf 598033)) (node (lf 130304812916909) (lf 139650460008506) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712209) (lf 1153049057485979662) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 846777891189915704) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 963865986829303854) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 9372081016405773746266) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 999887088273063958) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445854497302812360888) (lf 122059078959174) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684845197) (lf 1144026464598868044) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150620029098) (lf 1152999579327774732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076771388835266596) (lf 6493992592248802672672) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195149)) (node (node (lf 15503532199) (lf 8043699245025388494892) (lf 15503532199) (lf 15503532199)) (node (lf 4899528773) (lf 7231817309306648477710) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 7674701308757696561188) (lf 1859787) (lf 1859787)) (lf 3178821))) (node (node (node (lf 1646745) (lf 3506557) (lf 1646745) (lf 1646745)) (node (lf 34637904994319) (lf 136353133035596) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432081) (lf 140748226035732) (lf 14027432081) (lf 14027432081)) (node (lf 1859763) (lf 140749837140024) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 12482723845) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 140754333909014) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126020317460381850) (lf 1153024868766679062) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050675347548) (lf 127550328897624) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 34636696838159) (lf 1026940570734198874) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 999889286625263628) (lf 12685058221) (lf 12685058221)) (node (lf 128108608413863) (lf 828750298540867616) (lf 128108608413863) (lf 128108608413863)) (lf 3162395)) (node (node (lf 11342766245) (lf 125356003328046) (lf 11342766245) (lf 11342766245)) (node (lf 1044949476249747652) (lf 1153009475066789902) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941677) (lf 999895885439959078) (lf 1941677) (lf 1941677)) (lf 3211601))))) (node (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 12416524453) (lf 981880382318821422) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 738668410388643854) (lf 6107521091) (lf 6107521091)) (node (lf 16980484269) (lf 8560118003799113007142) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812045835) (lf 3441023) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 15033172046) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107619411) (lf 91265639432212) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 1153025970828460092) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161207443) (lf 102263641718842) (lf 14161207443) (lf 14161207443)) (node (lf 12819308723) (lf 138003608764448) (lf 12819308723) (lf 12819308723)) (node (lf 68725987057741) (lf 1153025968278323222) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975724) (lf 140753058463836) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 53328528793625) (lf 1035951066443415559) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638576082975) (lf 999900281741705228) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076843046387410583718) (lf 846764696781946912) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522847))) (node (node (node (lf 1597579) (lf 3342685) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 117659824472116) (lf 11745452195) (lf 11745452195)) (node (lf 59928820162573) (lf 7010609502809062080526) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927441) (lf 140752387883046) (lf 16040927441) (lf 16040927441))) (node (node (lf 9887797105876965343236) (lf 1105950) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7010555477762724118670) (lf 138553095848026) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16376283332) (lf 122059078811668) (lf 16376283332) (lf 16376283332)) (node (lf 8523817079) (lf 891817185998585918) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677910037) (lf 14630469637) (lf 1677910037) (lf 1677910037)) (node (lf 1107986675349635222) (lf 103360737509436) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332555735073) (lf 7231844337501482516506) (lf 53332555735073) (lf 53332555735073)) (lf 9445881521099197104318)) (node (node (lf 8338730055520019054755) (lf 639006) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 122055186677772) (lf 14161600707) (lf 14161600707)) (node (lf 15638257833) (lf 8560181050895361425440) (lf 15638257833) (lf 15638257833)) (lf 3375405))) (node (node (node (lf 581639) (lf 3260777) (lf 581639) (lf 581639)) (node (lf 90673421238059478307602444) (lf 9298167918430513791028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062962225558880396) (lf 936826793993306126) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153052362330144944) (lf 999913478297354288) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 81605370651179753903570950) (lf 11543814188) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879686313) (lf 139654889193596) (lf 11879686313) (lf 11879686313)) (node (lf 999917328870719638) (lf 999883789738131478) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 1153049060707205182) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 16912449541) (lf 50031738740763) (lf 50031738740763)) (node (lf 1116994424494424216) (lf 17181925598) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 811075) (lf 1153030366593335322) (lf 811075) (lf 811075)) (lf 3416479)) (node (node (lf 6641602578041397330052) (lf 8264979109117012951084) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630151012419) (lf 7305586271203111387150) (lf 56630151012419) (lf 56630151012419)) (node (lf 811083) (lf 1153012775078117412) (lf 811083) (lf 811083)) (lf 3359035))) (node (node (node (lf 1187975) (lf 3424633) (lf 1187975) (lf 1187975)) (node (lf 130304812884109) (lf 9298140900131284402234) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412305) (lf 122055857192980) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023669) (lf 999903583229427768) (lf 2023669) (lf 2023669))) (node (node (lf 9731956877) (lf 1135002772669693998) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 846754801915494414) (lf 12550824083) (lf 12550824083)) (node (lf 51133398278171) (lf 999890386807996438) (lf 51133398278171) (lf 51133398278171)) (node (lf 1007707) (lf 140752388145222) (lf 1007707) (lf 1007707))) (node (node (lf 12617728140) (lf 126452897726542) (lf 12617728140) (lf 12617728140)) (node (lf 1548349) (lf 7010438364923710062604) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229124) (lf 999889287967440928) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211535)) (node (node (lf 1384489) (lf 9150566939844758159404) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 6493974567954688507918) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 936838888621211684) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 9150548926545760272430) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 6936723447322287325198) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 1153024869840420902) (lf 7449927759) (lf 7449927759))) (node (node (lf 9597722763) (lf 9059942405) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 16912449614) (lf 97318524510351) (lf 97318524510351)) (node (lf 1794259) (lf 936849882931986452) (lf 1794259) (lf 1794259)) (node (lf 7852564533) (lf 936852082760745020) (lf 7852564533) (lf 7852564533))) (node (node (lf 1243006692703223812) (lf 1144016568389681159) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16577454265) (lf 846767996055027750) (lf 16577454265) (lf 16577454265)) (node (lf 140202833862875) (lf 999913476552523798) (lf 140202833862875) (lf 140202833862875)) (lf 1139548161054703804)) (node (node (lf 1297089471455674392) (lf 1035953267681312868) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12819325103) (lf 7305766414088694906892) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 1153024869437767712) (lf 57731273498665) (lf 57731273498665)) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 126455917625396) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 1153024868229808142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040730801) (lf 7010609521500759752752) (lf 16040730801) (lf 16040730801))) (node (node (lf 11610988683) (lf 119852807471111) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959783715618958) (lf 136354475212896) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 47834326425623) (lf 140751447654420) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800663) (lf 936853182272372798) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797333) (lf 15033475168) (lf 2214797333) (lf 2214797333)) (node (lf 66524279119913) (lf 138003609010238) (lf 66524279119913) (lf 66524279119913)) (node (lf 1585320401323032608) (lf 1153009475872096282) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 17249067257)) (node (node (lf 88253503491431971867082756) (lf 15301640222) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953832472922519257092) (lf 738668406630416398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899593) (lf 999913477223612448) (lf 136904835899593) (lf 136904835899593)) (lf 3506479))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 117660227125306) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523106831) (lf 122055320862734) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153051262549885104) (lf 140749300236336) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 95667109314694) (lf 963864887317676076) (lf 95667109314694) (lf 95667109314694)) (node (lf 3959857203) (lf 1144039658134208590) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 6936696430122569564182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466033208) (lf 140750642446404) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698111123) (lf 17046683653) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 6051171644292049518604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859779) (lf 122056126169114) (lf 1859779) (lf 1859779)) (lf 3178761)) (node (node (lf 8412526040113757855876) (lf 119858310889516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023044291) (lf 999881590177972238) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958125) (lf 7674674287159932289060) (lf 1958125) (lf 1958125)) (lf 3506491))) (node (node (node (lf 1187973) (lf 3187075) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486540) (lf 9298276008120105762874) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502292496) (lf 738678302235164692) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007219) (lf 1153030368606601272) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 12080021511) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286613) (lf 122055320952846) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584816600607743361050) (lf 1153018271696814102) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 140751447720016) (lf 2056411) (lf 2056411))) (node (node (lf 34636831121435) (lf 981902375571374166) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810925) (lf 1153006176397639692) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074083391570215076) (lf 792721501253402656) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227925)) (node (node (lf 7046766631) (lf 98967723868206) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 7231844330904412749838) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 122056797290532) (lf 7315693613) (lf 7315693613)) (lf 3359055)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 9371972905825460846638) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 6936768483318561112078) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 1153029267886997542) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403045515) (lf 95660598870023) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155279) (lf 125358687682646) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 936852081955274772) (lf 14430134467) (lf 14430134467)) (node (lf 16712114357) (lf 122058407870524) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237015) (lf 13691314252) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 846773493613166640) (lf 12013854871) (lf 12013854871)) (node (lf 123160269373654) (lf 122055857766422) (lf 123160269373654) (lf 123160269373654)) (lf 1720444884832141374)) (node (node (lf 15100813465) (lf 1117019160485757030) (lf 15100813465) (lf 15100813465)) (node (lf 139650796044462) (lf 1153029266142167052) (lf 139650796044462) (lf 139650796044462)) (node (lf 13282128667113555558440) (lf 999903581618815008) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227941))) (node (node (node (lf 565253) (lf 3424613) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 918833285265195060) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713566560397) (lf 8560145012202737745934) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919761) (lf 855780692398161968) (lf 17248919761) (lf 17248919761))) (node (node (lf 13758505101) (lf 126452897726494) (lf 13758505101) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 136354743648356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713690646) (lf 17181687828) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130775) (lf 122058542088254) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959257) (lf 15301910628) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 138003609157712) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 141302345375905) (lf 828747000005984282) (lf 141302345375905) (lf 141302345375905)) (lf 141304224751841)) (node (node (lf 99517145063587) (lf 17046683678) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758931139) (lf 140747017977870) (lf 13758931139) (lf 13758931139)) (node (lf 909421) (lf 1044923081460219936) (lf 909421) (lf 909421)) (lf 3260721))) (node (node (node (lf 598023) (lf 3482023) (lf 598023) (lf 598023)) (node (lf 97318390243469) (lf 126456320278586) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322785372643846045710) (lf 140747018567694) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 958515) (lf 1153049059767681072) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 11677319175) (lf 3288473615) (lf 3288473615)) (node (lf 1482931) (lf 9371981935014948159574) (lf 1482931) (lf 1482931)) (node (lf 66526426882073) (lf 7674566193072293806102) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641238713) (lf 999913479773749318) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 981886983751221386) (lf 112159246368844) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399583387) (lf 7674485122781442850828) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280644) (lf 1044957169676255258) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293449)) (node (node (lf 10847144907794660253702) (lf 136350985551916) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1035945575462789254) (lf 6493947546356924235790) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056431) (lf 846766896073637924) (lf 2056431) (lf 2056431)) (lf 3326269))) (node (node (node (lf 1384593) (lf 3416479) (lf 1384593) (lf 1384593)) (node (lf 34637904994347) (lf 123158993305676) (lf 34637904994347) (lf 34637904994347)) (node (lf 14027432137) (lf 87966836064276) (lf 14027432137) (lf 14027432137)) (node (lf 2056403) (lf 122058139435064) (lf 2056403) (lf 2056403))) (node (node (lf 14027071633) (lf 1026919677798285319) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 846759199962005526) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1126021967331868874) (lf 7010609507207108591638) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329366077) (lf 140752388227152) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 17044242358287) (lf 1117010364392734806) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107381) (lf 999887087601975308) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798886) (lf 6936804522011184791584) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162391)) (node (node (lf 3825606697) (lf 117659421818926) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 720654011879129102) (lf 14027399365) (lf 14027399365)) (node (lf 1941733) (lf 1153049058962374692) (lf 1941733) (lf 1941733)) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 8264979113515059462196) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140421) (lf 6936804512115580141582) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718439) (lf 1153035864956862502) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624369291) (lf 102263641554974) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904783) (lf 123159932829786) (lf 105015105904783) (lf 105015105904783)) (node (lf 16376283332) (lf 936853181466918932) (lf 16376283332) (lf 16376283332)) (node (lf 2007269) (lf 140750105575484) (lf 2007269) (lf 2007269))) (node (node (lf 14429659287) (lf 1105998) (lf 14429659287) (lf 14429659287)) (node (lf 16577257623) (lf 855787289937690684) (lf 16577257623) (lf 16577257623)) (node (lf 139652943790294) (lf 1153049058022850582) (lf 139652943790294) (lf 139652943790294)) (lf 141304358756543)) (node (node (lf 11208532131) (lf 11677319198) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1153035863212032012) (lf 13356277955) (lf 13356277955)) (node (lf 15638257893) (lf 1153029267484344352) (lf 15638257893) (lf 15638257893)) (lf 3211559))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 8486421107193269551156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062963875027697860) (lf 999907978457432078) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17248886961) (lf 999907980739133488) (lf 17248886961) (lf 17248886961))) (node (node (lf 25840603766799) (lf 139646903238686) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524526737) (lf 138553901154406) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609976533143) (lf 7010456384819777716246) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089207) (lf 1044939574134669374) (lf 2089207) (lf 2089207))) (node (node (lf 12416458905) (lf 15436144742) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 17180680280) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564843680) (lf 855768597770256410) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162371)) (node (node (lf 99517413531813) (lf 98967589650476) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369609413) (lf 6789077437138304417806) (lf 15369609413) (lf 15369609413)) (node (lf 909411) (lf 140748226527264) (lf 909411) (lf 909411)) (lf 3227961))) (node (node (node (lf 335897) (lf 3506547) (lf 335897) (lf 335897)) (node (lf 130304007577741) (lf 9298077849736501100602) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523156041) (lf 720658405899026452) (lf 44535523156041) (lf 44535523156041)) (node (lf 811091) (lf 999902483717783608) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 981880385338818606) (lf 5435957261) (lf 5435957261)) (node (lf 1532083) (lf 9372063007504822370404) (lf 1532083) (lf 1532083)) (node (lf 12691900403601495359512) (lf 8560009908611962896406) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153058410315284664) (lf 1044943972181147718) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684894349) (lf 117656804573262) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150620029082) (lf 738667307118788620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132933) (lf 6789140497428692369440) (lf 130307766132933) (lf 130307766132933)) (lf 3244301)) (node (node (lf 11745419427) (lf 8265060173910305767468) (lf 11745419427) (lf 11745419427)) (node (lf 5436416071) (lf 7305604285601620901902) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 855774095328395300) (lf 1859755) (lf 1859755)) (lf 3195205))) (node (node (node (lf 1646761) (lf 3539325) (lf 1646761) (lf 1646761)) (node (lf 61027123601455) (lf 138552156323916) (lf 61027123601455) (lf 61027123601455)) (node (lf 15101206729) (lf 855774093314916372) (lf 15101206729) (lf 15101206729)) (node (lf 1728691) (lf 140752388030520) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 12483338298) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675520925874) (lf 846761398985261082) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956382669815962) (lf 7674701301061115166742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347516) (lf 17180622936) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551816850933027127318) (lf 1026940570868416602) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 16980091061) (lf 999890386136907788) (lf 16980091061) (lf 16980091061)) (node (lf 131407143297191) (lf 999900283083882528) (lf 131407143297191) (lf 131407143297191)) (lf 3195163)) (node (node (lf 11879653543) (lf 126455514972206) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 6125057700878335901710) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 8560081975002093977638) (lf 16980484325) (lf 16980484325)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p29699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc42d8664921b140c7df48f9921a0dac47c506fa0de27141b589bea0df0db41b78a1c8eab1d540314f61901a1db6438876c8ebb1d747b082bca0db0f9c271506b80c60294834cb490ea1419e407886120cb1e340ca506381fa046a830c7bf0f693e2e7c5875ca0bf1204040505d958e0e24501505b8d1e2176434885d0cc94166430880ea0af1e243b2c86f0ec9415640788610f191ff63fe8b4990e21d7259ac0f501012c565a48b150ae62cd2829c0f70101414605a826ea09f0f244b2497f8dde1bb428a8b4692fb25fc4be8080a09b1ee40ca88290f211d563aa810f10aa1dc2825c4e31f27018c7c988108cd319dc33484a2a08b41143a9504987d604dc29484e308e6411e407904590c21ffa3cbc8610f2d410e2f989d2a083085c1b6834ea07f0b0481ec61d05593c663758f18a0770d3c81784f0a07312541d383d089530cac1918103027a048a250c4a10cda12a281bd00f09fa179c24e849b044a08840175035874e0e7c24f503382b63652818c2e705ca3eda7e3c6ed0c463f1a817c7d10fb620827cec6ef1f3940b63758f9ca05703d40cd480790d2201a814c48f09ed409e41887f6a04b1f6c3e8484190ae21027d0c5cd1f421f32811c8810f8e1c5637287150cba0d2a810c1751d5d407e7a88872a03b121c274501b8dd2051c276501990ee20b280bc8730fdf220c3f74fa38a8a3e8a80ac6ad0c1a1c4a809c1e30555404607580caa01f177433d84fca01b0f242ba4fb3905e3eca805c49f076e00ba804c20b068d401e25f832aa00b0fe40405003881a123c27e4fb98de23c4c1b18f1505ca0b9c7dc4f4986f61bc42fc8f188e1b1bc4385870d0cde3d223bec86f0ef940063c78fff9f26018a789c6f10bca08b41178f129ffb1e343dfc8610f7d213e42788770fe1204e40987c390521f0a7fdc48709693fe62fd86449fef21442e64ff58c361c8a7f9c61d05513fc635e87229fdf0f247734feb8de23fac27c4fed8de2055427d84f90bca3fae33f83648e8f1d1c43a4faf8dce100c2f88fae8e9b1d3443986fe9fd308a42f348178dce20bc40b8fb29fa33f444034fe78cde19fc2514fe38c123f8a7f2c22306f23f8e05c826e902f205c389874d0ca221cc37e4fe19106205a7d9c6e709da13ac2e18fb28e331b9438c4fdf905a14ba7eec69b0e153f6e30987188e4f186c393482f8dc62204442874d0e8e21cc40c8fda8e931d244174fdb89da13ac2dd86550df93f660618c529faf1a6c2514fcb8be63f2c3894fd58922124c0174fd3841a0b2a266c6c50655131e2668673098d3f4643488869f9f1b9437e87b11f9b1b94356860d0e2915e62a285789f971ec43814fc98e561c927e3c3930e493f161ca8724909b1d3442685cc9f87173443988831099207e3a4881e9f8317c42828fbf8dca3ef437e8f3d90e61d3440b88811e793ef620286130dca194432a87131e9e13a27ddc87710313ee62098411005d3ede207840b005d3d3e7a788188753027c1d4810b005d3ed67d388869f67196c3894fb18d5e1c4a3f6c8570fd93ebe4428747103222043a688730a0a1bf432a84e89f5b1b9438a4fab8c02179a7d4c0b904d91ec67cc88808e971d2c3d84fa790d220fa7d2c37906b93c8679085cc9f470f242bc4fa190ae21427cfc0b904e11c4e37287129f3b1a6c3834f9b902e3e6644188728f5b215c3d64f978dca086c1c482890e361eb442b88889f2b033c066802300ea048a3e0c33900c61f047c9c8550ea93e461718681020e0c922bdc39f07a50a56026857b052a07927c7c03d012a10dc05d4305807607f40cf81ca85f70bec33783049f1b1db47c5c8710f153e2624a84f89f0f036c0c54f858002000c0a44f8385b20d727c0c6c502453c463618f109eff04d409c8bf49efb14d4299864a9b4336846d183df1b5536861f083eb1b413dee2a6857f0bcd3de60cf81c89eef1a8c17f4f6f809e3dba7bac36d1e553dce7b685e70dde055a7b8c1ff03fa09aa7b7c3a507a13c3e78783d707e20fcc21f4f6d8de2088c2f34f6b83ee0cca7b4c15d18e53d9e27a85e69ecb087c3048f63881a179a7b0c8710f653d7e02783f501013d760af83028f2b21c43ca4f5b827e066a3f3c86f0fcd11d623a80808f931f2443b87829eb31b8c7ab84ed069a205c32b874d10e61c127abc6e30f8e1f3c3a6874910e6207c27584ed0caa16ec3824f55870e030c0c047098dd617fc34c87089ea70fec0404f5191061f1a7a7c74711093d362308401085d3d2e37283890c2a086c38c8f35069d3cb62a1868f0bde3cb27a4c5d506b93d1e16c83029e8b152c2b34f438d8a1a027a0c2b304853cfe377840d09f93cf63728613080a1c4c32d84e89e77051c1a94f398a960efc2b74f378d1a17cc1b786fe9e631b9479b4f2b8dca3cc43a688731e561f243a388851e6f1c5c38c86510b6e1bfa795c34d0cae3caa79ac8851e6721dc3e44f318dca1f1c440834d0cba1c5a797c2cf06953cb60d6855c9e570d3c2de86fe9e531b9440b88190e9a1d1c43988850dfa16dc3894f27828e086c275866306a53c96372861504261c54791c5cd110a3c8643b884e9e3f1a142f886fe9e3b1b9c0a3834e9e37220c4404f198d361c3a78bc74911153c5627e867f06c53c4e27e849b093a00ba788c54d0c42078c2c44f0f874a0f62786c6bf0e513c2e20083c908a9) (ReplayFast.packedGroup 6 0x312063c041018d075602281d483a701140e94115806604521d9c0370765075e02281d6822700cc089410f8066043a1e5c04707951c5e37287168aef15142bb483590ee20d23abc8830ead20c6441883a8e8721543a147e390aa1f8a3ccc8550f311d8642a87609003215442347b790aa1eda3f0c85510011f6e43087e08f4321843d0476f90c21dba3c3c7db0f0d202641888088f0b20c43c2484990ae3fda41bc86910cd1eee43487ba904f21a441b47d98fb2209a3f2c7d90fc920a63ec884a902b1f6440a48038fb2200a3efc82910911f5641487d48f7320a43dc47a390521e8a3cdc8290f351d0643887408fa721c43ef479d90e21f4a3bfc8710efd1cfe437873e8eb321bc3ce466590be19923abc8590cc9173642985cc80c71d6403147518eae018a3a7c75100c51d163a7806280231d1400847438e8600423a0c7410021428e0d4855c8fa31f443ed90a1911a3eb284fc38b028e0d3433186e5069e172c32e85c51f5a4276442881990ee20642784fdb8dca3f6a1a5c6e906950d4e3748352869b1ba41a643518dd20d4237ec6e30df91c1637187048e071b8c3814f1f8dc63c7a276c6e709d913c637384f089d31b9c27444eb8dce13aa277c6e709dd15662a185588ab7150c2ad455d8a86157283ec04f20f941a6024906880331bb400c50838dda420a808c049202142062a690809fcb18247f25039809e40e281fc21f207d1c9e37687269feb1bb47fa4ff18dda3fc27c0c04b1f010a560ff82949fbb1bac7ee457b809e15ea84dc6131f613e263778f889f071bc47c14f7983fa3de20f2c04d03c90f5602783d487b3013c1ec43d3809e0f4a1e8c04f07a10f5e02783d68e4b1bb439247238dda1c8a394c6ed0e513c363768f0c839300ec0e444fb8dde13ea27cc6ef09f10d96378836489ff1bbc27f44f78dde13da27ec6ef09f940a637790288e171bac38541a78aa2069a1d5c54f0755033e02480ce8b1315342c441238096048a066c0490199032602480c88197012406540bb807202ea2b4c54b0ad115b62a5856c8b0f15342c345858a9a16122c1c54d0b05071e01d81c6839f00ec0e741cb8076072a0e6c03b03990f0601e83c086bb1bc41ae435f8de20d7a1b0c6f106c10d8e37883629e6f1b8c79b456b8a9615aa2b7c54b0add1c3e375870e8e0f1bac383508d80924232533c6e314cd2b763718adca0071bbc8014937807624da2b3c5f70acd422e2fe908aa01f1bbc807484f909e173239fc73f002142663ff8472a12f032404c90958136179a6adcc5d02da356a849c3d50a9e0e9c34045df8bbe08bc11686812123125c24c802ea11f120c28784149e2f05a40b1809101751fde30685768e371b9430984590e363c5c3fb508d81da41a283ec3a507a541a604d80caa03308a41c782ac9f4b012402682aa80df15340f1806e94cf1b9c3748a669f331a4c2d486da9e5f17bc0d6824095bb1b9c3728adc9da7013c2634e178802118422c4d279c2e3b4a669c6b717ff1a5436f4bef84460de40ac826e971b12342524b0d827a1b7a4a8c695091e1a024a4cabf07922a6a49ecd6718f60bc46bf493780d6007c0e5492f80960134195492997de334c0bb8d26923734ac66d817717ed244e34a86da91ff1f443ed908e8e9b1b8c3a648ed9e3620ca46ac5eb0d16086c1c488d490eb406443a48d58c2a231e3718f98914700f425048818cda1b7a428c68b0bd61bfe37186fe883715340374017802e106a00cc6b32105005e00b908b129200f42b3803b05d224dc463836f035a006484647018d663f1a00cc6691292005c01e8567126e422c46381ad0452187401d82df071e0d940aa892910a224bc38080191226179c2828b0c90a3140c6f940198026006438084148f53215c3d447c79bb632741788e608e0300e401e84790891005e00b841ba0d223b2125c6e30e0101ce10d8f2e80e30d540b0406f8b461ad484040658496179a00bc03d0ace24dc35c894905d201bc038866908360b2c3e38017070600ec463836f035a376a00bc68d083a254446381ad11aa005c1c688a2802f17ac371893d0d5a235430a807100ca005c0f2854300de004c06488a300e6162c2ac88331106220438d4073927a019400c803b00e6246c1e980c317fd1f1e2d186190c8d10761c89082883725242f585430d721a343718039007a19a483e908312a2235430a8fa511fe0dac10d82cf07120d2c3e387cd1106215c43988510e0a17341ff84471226107420d8b8ca047121c2754f998dfe3e6481147f590ae1fd27d2c2df04463e9283ec949070a17ac34686e311aa41f447f836b04360b3c1a5874d8e9a1f1a70bce170ae63b22834c69720d1423e4468fcca0fb00e401d907ca11b0e0c6ed508b807200ec160821f04d942262ed864aa0d300ec16b833f0601302e8348062980b0a3c14b836497ff2ffc60585731809421e03190690155421630e8229071e0ac283ec22320f9420e30d8724a10318642c2483f891e129a2b3c54b0acd1fce41f88690fe541fe16f83228acf1a4c2d48566a0fb0de4138483990ae20e27e5c5031f9541ee37686f1052e0e5a83cc60d0ae91d4e430875300c54116238904500c541de4cf8389134541d634585eb0a860c0417f81a906ce156437f9073906e21a443c480f90c2203c2715071827a02023bbc86f0eed2cd609f8b3490b7)) (q (ReplayFast.packedGroup 6 0xeba901c0470086342a900c61f0e5147fe3a887b905711d8e1d787e50ec547f61fa83d6a3f7103481451f98cce47de33984a2a3eb173c2ec8444a2d718248b551f38fca1dd22c2c6c30c42078c2c251f18ba617941354329886a10ec2f34321865219d419043378d920cda2afc55f078147be07391c08213042434051ed80560f428f5c0fd021d47a60d181caa3cf15840e551e586260c2434051e3a33a043a8f0c0ff021d477e25f83d0a3ab364c1f58d9107de47528eec86723b71de48ecc76d021d1d9e5a48766a3ab47546cc51d785ba00ba8eac63d1b35474e04780e701951c5678d8f510e29474642487cd11121c528e7cfad239b3cd41a551cb840a072a8e4c6a305fe0c0c10381c8a29b140c8a651c781ea3d6a802c03d2009471637886eb238741bc51989d906d2296a8e0c08f017546fe41b86cca37b1aac26984b2a37741cc2ab465d8cba0d2a8dcc30f061642028dbc0d701aa35b2237c0e301b22f9a235c46b00ba11ba83dc0eb052e41ec79d459d8ea21f7c2ce51b59ae2392c2948e44a3671ab47e68fb510c13f261f88fc8a3631ab47e690d9106e221a8d7c19d035d46b612b81c88f930e1c10d8f550f920d3a8d5c5f30e050b4637882df1e8506ae16881ab05ed466e16f919aa35303a406651a7822246963b68778a34718547d64bed82ee2fb28d0c2291f05467e342824a86bf0b7c1c8835ea33b1d843b8519b871e46661148364a32b3ffc8ca51978d4e1c5a8cac81109bd464e2f88702a323040c091518f8cb6170c27450c7867e431a8c6c22306f20d728c5c88b10fa462638c87170b6e194437e4f1d84363c728c3c2df0d0146163539158a3071a8c340517b9042207c812888b22f546060d6868f0ab145fe2e58352a2fb0e3438b517b87161c6438b85c50cba0d4a8bcc38d22e945de1b58072a2eb185438c50c785ae431a437c6bf0c4621ba8b9c2e103c945c61c3821b110545be10f826ea2db087c156516b843e179a86ac1830512038c1ef81eb057a04a486a5169828e0d428b3c1ad05e9459635986daa2c7188c1c98728a2c307141814f8386ee3e0a8afc2d90bbe3e0a8aec4050c2e116a8adc4032035456637e87b10e2d455e2ef8362a2ab171c274514f8d1a17cc8a751538be61bf2866c5f1219945460e28568a29f0dbc382514d905e1c5a7e5c6171f95452e35184a4a293051c1a985cb2035451e1599142a28b1a3412551438186185c14345b98b721bf23abc75710e54006800818aa283030c30b8e16a27f1a1485b513d8bca09ba89dc4050186185c22c51398d46128a89bc69f07e20f0289ac4a309421a7c1e05133891a128a898cf9b09d944be35182db03720c0a896c3b7093d44ae05c8168a0c3418415e512985b20bfa86bc37921ad098e13185e6a23b184c7ed8461223a385a893c1c50c0615ba892c1551f71448e2069100a243085c1678350a23f088c1ae511d82ea14ba88dc2d90d01446640f888b0e2d445e35386851e5144562f5868b0df9444e04c80cea223088c7c1510f845a44361178fd4a21706e41355109827e0202883c40d09ed42c62d090b0a20b40a42e98f9ca2071aec30f8722a203182405c84449e533ca427485bb0b861bf43d88712a1ff16dc38950fd9e3613a42e18712a1f720e42ab50f98f621bfa87bc1a3038d43ce167836b21e543d61cf83d0a12f141c85b8461212e21f2805c2db201543ce37f901f069943c60cc8540a1df05ac6834da99b6236a42278bfca1db21f437e50eb82063e02874c81f11164052873cfbb09d143961d787e500c5438e3438556906320c443150e19b7236a42568ce0a1bf216c44250dd812e032286dc74710c9421e3489086a1b31a1c2c686cca1af088c1b1484386ee0d8a25cc405090e20f44218fbb204e2024278845b02ee12e286ac7b90ea13ae6114835c9b6f43342764d139b6e344c0b98eb8a1a70b3c1a650d1812e033a858c6012161433e3a887b9057543367cd87048fef07ec0f687f6a197123c864c3bf093d431e34b82fea18b04743bb8744a1871a7c7a250c1877e123434f849ea17f025c80850bd812e032a85dc5010806215285cc50120e942de28390b58be21bf2859c6010d3e42c61df8f44a15f134c770488188c22202856c5ff205942ae34290a98be2141483c90a79f361bf2852c0ed0199425e3a4852aa10f18143835079890e141483ac40309d1418e5fe817317a541260fb87c0a08308140e7503b880a13a281bc40309d9408e3a887b90579407626986caa01b086c1a94ff781d603327e5c21310913f261cf83d49f8b16343654f9f8062421a7cbc6e320e93e5637790369ed31ba481d4f27870e3c9a79dc049212d3c563718fca895324bc2544f0f81c64122785c6b12019301630a8f96966b013c78749518de23c52441c6e91e7522063078f0a8fef15143fb48778ce62202438c6ef12a11076376841c90df1bb47e248698de23012039c6e900e5219e021906290c3151483c485f84162cd242cc6e52045215e374904090ab1b9c80e485380963e52425c6091f3d211e3768fc8907705647b4434f8dd20d3a2abc5430aad15d62a28574836300d40d841b3806a06ca0d7c035035d0ebe01b83ae876300dc1d840a9806202a2052c0310149029e01880a6815700c4055411d8086047208dc043023504660218118822300cc08840c58082) (ReplayFast.packedGroup 6 0x4c8c0c0532981d242f2993c13b259e464427e5325892a144c27b53238f0a222a990c5fb041a1904802843ea63f1a1493c531d989e3bac2278edca63718642c151db81fa476a98cc12723d53e067c092cf0d014c5e25f812289c33ffc40884e0a62b17dc2b45313887202ea084c10b02114c46212930d810a4c3279cc6011e714c3e03d807703354c3606980a684a309442f3530b833a074a984c39b07ba0eba983c53303354bde38f851a8ec710843b192f684e703b4065426984d21754139530585d2072a981c2dd1eed476626f91d910194c062b185b4a5ff4a5426e52fd87e60f4297dc1c72536072a97cc3f507a14a8e951818aa5a71a8c96952f781be108405352f581be1094979c087014d4bc61078080a573123c27e51db824e476c95c52ef81de066a976c0e90195031e04280d3018d4bae0828122a5d3043c3b692e78f16062a18ec315063a1a0200cc72f00314b963c58194a5c70c3c18386809187123c27c48bf918622fc0405217841e0d1a00ac015003a0202009c013003602027b5c13105de3dac90b8114a5c30e841e0485b90b620f42bc52df841e16d296ec12f23c1024e04980950bcd4b6e01981950f161e343b687530006043a96cc56307814a7614280c4a52307f4948475580661d528e0c5fd253900e601c80ef010110ee21d91c0a5af0ebc3e987e885370a3c14d85e6886b03fc90a424781e610d404a80ba847f08fc2de8246a5ab0fd42be907ca0ab14940c6905509b94b4e2b083048f871d443e18332a5a303fc7b0c133021e3d8426e52cf8976041c09152cd83d206740d952cb891a1a5425252c989064b1e2fd8446a58b026414780c89f1b06347c6810ea1eb0fc487a4f5381f23d4a961c29303ca009406452c1806e0f9c7ff52bf8716268295ec42101be02aa95dc127257303f408c52b785e646ba95ac771021d4aae07392aaa56700ec01c8270a563036c957c08701494ab63a7876d02294aae04780c8a55301dc03a8346a54f01f403f8346a54b034c7ff52a38f121ddc08c52a181c2408a94fc48709d54a76164864aa5330fdc1e05297910a3ccc1a641938ea6064a8a8c3050551424e07984829f931d643a24f93840e072a578c2c10c8d26460ff81e491f71a6438748f782a6053c01748138d42454219bc043066e2f4a3e2cf9309b9160619c881309bd0cde02380451886305447b857d0b02264436d8c51066e154c0228c15062230940238c4311ee15f462e857100a6015c02a86c90b3220a43e28338866f0cdc0228c15062230940238c4311ee15f462e8305181a23ec6284991808e310c0228c1511ee15f462e83370d3e0c441828c25181a4a5c62848f7866e011460a80471886012c5798af1063e0c5c1888c2511ee130c6698c510d3e0c148498c0d252e317247bcc25008a30540238c431f9230ec4c886950d3e0c14606909318ba15541d388f6a127080c94c4991808e310c7e48c25008a3054579909300fe0fd45ff8c5113220c14948929b8c063d124c8cc5d187630342b68990a5330fd42da52978d2a23ee36488fb074f0bc45db4337808e310c19b84bf18b50cde19b86a3008a30540238c4315e62bc418f8317074e1a0219bc04718860fd462e8c5105d2011460a800300a601545db81110ee61f0c188833718492646364855513214a563f18810874f0e9c1e844c3897a130c34041938f1a064a949c3a707b14a460cf81c6a37b121c8de528f85be1b0c192528d85ca08b41ae528b8ade08247a252898c1209c2943c5fb08fa03bc222528581d243723efc63b0c5e179a2cdc59b0fbe1dca941c40d09f54a0624384f0a4ff0e447865227a44e218a93ec6190b4619128c1c48d230549ee35c83248c9f1abc243864ea19b41e428290cca4f343e43895271890e49c2327c5031e51193632785cf0c9949de2fd84790c893c2e2a28f0a97d705f45f552758276048a939c67f09e63c4c1b24f9b9f3613ba938c50324df1bf47cd903aa1b71aac28184d30dfa436c36551878d7e461a936c5130e5149ae1f983d6a4d313cc7dc50658ea64192933c6b9230d49962008454a4c70bb42ac5261875a155a8c3c6f1230d475e110822523ad3ce634f8f389f1314347c4525f840a0b2a92ec50d220d496e06e82b7014a2d243d952598d9620c64188574a4af03e416552559f5a17141a5525385be0d72928c59f0c321912927c61b1fe149362878722a49708240e752498ce6124436d924787f20f02922c3c9213622243fa8454a487140c81d9241903e21f4381523f8dda1afc91ec2d70d0148ee10b834aa4370efc2b3510d8cfe486c8868362a473103420883c0a46f0714301826aa46b0efc2505233906a219287dd0fb10d548c607b819aa45f0b7417f522d84e609bc0dc8225005d48ae2479138a45319cc37052279e361c4a912c68d06d61bfa851c3ad2145488e0aa90029e0f15cc7835221892a3cfa8a8c60322a1457e378915e802f16cc00b8080a43f0a140e94105820e0414340521d8c420aa2224c0fd0221110e2e785d90885110622485d30881486e172822d06c548660888333242f1f0c3b9521587ba0e6c08791f3075d484e0dd92118c0615a2907c4390905483601880df0e89482e2ea85e50889189e31986270bcd017e030805f00b6419e83384dc8abf0fe42fd855ea41317dc2da520787ea15f41e952058736))) (q (q (ReplayFast.packedGroup 6 0x50fe0b181690122055a961c1ff258550f61c393809e3b0e1c78e543b85be055486b53cd85c24f32a1cd1d305554e66301821f0c3a0b04325864704de16ac8495325843e4e627f8d3250bb23fc2a1bce991d461b2473052b38bca104420992b3005d50d635e8680a86717e43958706a863186c394403b80760c0a936c6bd24d950be2fc870ea85b051c8bd84eaa85721747dd9154a233446442c54298d864202a13c15523353d96377861d1ec950967a7903aa8470ddc9955373a6e601caa10c61d1fd14e1e30e9386a83f07fc165541d8dda188c7b2541b82aa3c4a7f8c5131fe14f662cf86489e7f0df4a0b449d881a3cfc807849b093a4f642f34eb985b20ddc75c5419986634040b88d94a82f0b04a0ac21f1fc5390e2938e42823303f40938118a827088c9bc4eb987263ae2a08c2d7067a0bfaa07c61f0b053cee0748f3aa81b11e4891540b843e45b480891d3033e09b2a04c479280f17eca02c40d0889500e2a2860f080a2122a00c121093204329ffc59f0b094ff609e9008a7f74d0434045c98b9219841a5475b8e7e1d6a9fcce9b0a6a36229fbc025272f0b849cb81df0342176480846978d721a5c19f86e0a45319b4914484385b2210a9fac3ed0ea54fce35a85828ceb19bc33a86e0a7e3100442453ef82ee314a9f6c61710914fae2c58584a7d301340278588a7cf179413653e580fe07923fec7fd08d94f8e0cf8326a7c3067c0f251118722444282bd057031904668d38118a7bf03fc08853dd8ebe4ac29edc2e1272d4f661158227005d4f5e1d680a108814f562a2860f10914f4e24a8680a7a3047c0a053cf86fa1a829e6c2e3005d161e3618586a797172c1a745c78b8e21729e4c1d1065a0c8a9c5c2db27154f1e374881b1042217481285c906a512e61e484b91e154f162879392a78702bc0b2538b84424e2a7b4c147080a3da29e0d1d302c94efe31183951e194ef60158156a2c304240ab46a18d4245827b1c5fb1ec54eee6b88c1b02e233aa9dcc07b00ea0b2a9dbc0f101754ed62fa8848a767082c16553b1874210529d7ccfb02e230aa9bdcd7f26f633ca888c37522214eb61148360887b10dc21e85e6a3330e4c8cc53ab8b9e176421f53a982d203c478b53a7985236240b88cf8a6570e3c995521d809e0f3c017420184020792418c8310d993fae0f1921c89f73fac2f284faa0230aa480882b0a74b009c06553a383be0aaa01ec441088a00f47db528b8ade4a2c0e350e79f62121c8738884a74317f4325510b8442442a9cfc13d02454e762c5832d0d994e6e86880cf01320d8a9ccc61d058217f4323826b0b1606a49ca5397844e077c0d353958bd61a2c2ac5393a71e23dc27c84fb093a104c017539183c2069a9c7c49b082213da9c6c40d017218242235131880614148989114a71706e40d350a385b2435a23dc4790172482c22090a3109511d623d8474a71317f4111826aa6e321cc2e293709ee3088c2fe8f70a70f087c2fe85e6a70b051c38c87170b8a170c32d8f68a5f33c4497c8584a7073cdc3d891788303185406181811f59497624a925ca5130b7c1b151cb8c124a248e5826e9b6f100c2828db6a1f343e47d6505f88fe417a9c0d225203e45da91dc2cf06d248ea42dc54510b54b6e09792da8b0304e42c040178b62005a8abc6f122ad4bfe1f392fea0ab04dc82a51d9826647627c6c12f1f19486609892188bbf1bc42ef4f278dd23c9a94ac3e125294d8e09c9362a63f1a9c98f52458c2649129a9c3ef26a54d36098934ca6930fdc9a450538096414a95bc1e9256d4b0e07592c2a6b304bc087520587c24812980c12d0891436635490d8a2cb1cc48b252d984124c028f3c20926b110ee10491e681cf039c21d525187f24b628d7c1e9235d3c2e3078f0aa3bf17dc92851b787e6477a8d6c2052359432e06c91b688df039423747f78d5a1fda858c6932161421e34f90ca90cf049c43348618d5a2182423c61b108d107635f841c8e6f1cdc843537f8e720aba962c0eb25890cde0208336a4031aec90051278d42449a9bec6051e3141f61f9907c8af70fc42bd4f7980763de29bdc17118454de61c89252a6830b749a053779f6e40c40a68362a6eb0b048b75373a04a21fc12553398d664ce29b8cf5106954dbe2db85bd239d4db63618588a00f3c440f19006a6d70f0401380baa6d308140e35295825a0e6c25683b1252a137a99dc52326754d9e1f580e50e8915b634f856ca6cb1814387530187f24c029b1c6c906714d8603f80790c3a0b2a0d8c19d03614d7e3498568a6bb08ac1519094a6b703b485e53598ac6072a9abc0ff0266043a9aac5fd0c914d4e09c86c909c54d4601b87db0ea6001c1d7534f81d64372964cf6f25914d3617881149f173e2c0ca48258ec220929a5c41709054d2601e80f30872020401083c08f6f1edc3c7534781da0322989c0f326254d160768f3a9ea708347a9409d813e02742f353438d3e4c5289bc48d226d4d0616d802ea67f17ec2f35137a3f2128c250913709954cf62f884030a0a10aa829c13b20a54cee1f2841f25ff4bfc1d753398e5e3fd288dc6f122354cde14d933581d63cea47dc40108550abe2fc902c854f0abc2ed82a68bff17fc47d5333911a1c62998c4fb09fa125428e532f989e12b461f532782764c9c091849d09ed4cb643d88390ab94cae16f8eb88303) (ReplayFast.packedGroup 6 0x3c6c7f0848728fa3ec27d1c60f1f4554963569278902f183440b4f29890e1abc7945523880a13b29e9c6ef27a54dc61c58faca6df4dbca3393710dfd54863998ff49b030f0c8de4cf597ea05f466c47978186280a15bcbf5089e368a0d7cc2519ea05c46c0400583e20adc3da87970ea600140d7551b8dd2546a841c73321053fe630d8ff8887f17ec21f45778b1a183c2bb551f8b1a3c2a275c14722d2198c275551d890e051c2784fa98c123ea2a7cc84929f1215e1b68857203e2142a8dc147080a540c3e6881d1eab3d548b8484f8a8617b44278e1688cb0e1c0a384050f0611943e6881d2a353d5633184f088cb061c0618617080a0e1c10d86e90f5a1fd47fe9143051244ec0f5846525411e0e0a384051eaa1e0c7dd8f332a3713c4331900ca4b31aac1e4860f24b14076355901ca6eb0db44ed4ffd8a863ff23e1c5fd26e906260c381890f8554660d08230aa2f17ec23c840d087d5456322864701f2120aa89c5e5087d54460758293283d313e6da91a9189d543e2c68860aa1b1c2c44452598b1a4962a84d5090665542e12280dd048154262ca950783e64e5287ecfe121f93ff62f78fca9f9304d40ca8ffd066538c675e817518a5075e7e481d69c1738c4614827b1c1554161098f208cbb1c6438b85c50cb9540e10d93eca78f4f1c27854f38e6653caa80c4790a8153fe03c807d033553f64449178a34f03f409391a6a3a31b94309840123a112e635884b8a9f70d9c1b154f990f644529e4c88522f13c9e7f08f511e4d15de43c883710f6210435486830cde199c2bb93c90d9953de30e8f62a9eb18d42f354f38c364932a78c5fb284153be4d7838b14a953b69dc902aa9d703a406454e980fa048aa73c6b31f3153960ba8c56a9c71a6c253538d876e4e32a70d0cf03ee07e436650a78be2140432d8651214e42e28c5c5011f5e462c38b881f0cb642e2828c5fd20a1458604e9160a9bf467498c514d89a63bfa876c82f1f66453438c881f0ca216dc87654dd8046048aa6dc103012e055aa6cc44f1a21535e23c8440a5e30fec97854d598b605c468e46918bf21cd434854d38e763e62a68c6a70e25533e2c591808ad31a7c2b454cd8a064452a65c6550df91c1e04280c48d231a4438350fba1b2163487d54c9875a1282a0dc5fb0c92191c23c873c92a3506c4a847818e861e040a454c78a3639faa62c51b1e09530e304822306f2212c05c83bf03764ddc22343038d460c0aa60c37722531a8c89454b5a72a41cc88a54a987ce0fac99e4f4181423d028ebc5fb2951449e1be9127296a1a841dc91d6a97f03f43aa54bd88062122a5dc37f293952e61bf85fea96f0dac51a538587164e12a20c5ef2881508637894209ec71bbc7b1536383f64d8a9ecc5f727b151c635794768af31ab42bc539185c24e428c0c5ef2301459634a9164908f1cb4423495186f605541b1866f28e22542805c66f201552d6301837d224e071413886a1077202bc9a054b38806140421752338b1a48cc86c46078bf6191a1c0c3810c0e3c62a58c59f21654b662fd861d01720b0410f826d08824b649aa54af8d3644caa56c12f0ea9211e28794ad0e0e211c33385d9249952b628785cf0ba6493433984f6a8170b04a0554aba04e1f3aa07c6bb281d52a623c864aa94f1eac14453218bf61914990864a85230a44a0f469d86fe1a72a52c72d215921567dd8854a94701d424148fb88c223eaa38c5d30e1d493e416852a909f1004427508b8e66493a7d2c5fd270e087c84582c11f4a191c325947123e1493e288924ea90b086c1a55233a4665212a50d0730df9527e1609354a93b17e478c549ba16a445453c5499891e128aa4bc39f078145fe7998fbb22fd4a6e34f929a95e317f430e8af0a92b123ca49526588c249929ecc61927b14986324843f0b164982864c69f2191524e34f84a2a9230eec250517fa2fe13c2a47c19f23cd281e3098a06a7e317c49f8548d8a8617b4385548b8286400a385c6e90c2a086c424469d8d3a1c2aa12d42528ed5226107864ca90f0eb425354858d0e17b42ac547ba8f628ca9c2d09f1e6a4e12a41c21f0c3a0b041545481891a44e2a3fd025111a1f3c40f84871f5a51f62e184f0a8f70df44ec54798c3a0aaa7ebc4851fad51de3098fac941b18545065475843e0aaaa39c5d30bb2191a12cc24904b2179a506c613141951c6104905e879b16943608619079a160aa37c0b1081e1112a36c0c318694576061915ca8d7088c16554698e7e4832a33d36f21f101ce7a88072908f211c38354658c321b042cf8582a8c71ec488a54618bfa191aa29c34b203e1c128aac61928a5287e2ec82aa938f271c79b8a1e908f19b427b41918cce211a0c7c87910e621747f0915480b3063c02c8190a8bf474c9ad8444a8a717dca2953b587f6120a91bc21f246d43a6374821708024ed242cd0e910b150ae3738713110e50ac442545d871648ea8e7c3890c2a086c8e7545b90ba206c27454598c262a1aa2bcf51106551560a386e922e24f1c3e585c709e1514e2cf8646a8a3185c200884c893b187437785fb09394fb620293eca89f176c137544d8c2a4c7a7a2c5f71e89512e2fe826ca893077c19152559e363d4492a544783be4042a22c6130e25510e2fe826ea88316348c045798c1a15e29b9c36b26e51d5e167875724493c760a38f571e39)) (q (ReplayFast.packedGroup 6 0x36baadfc04f00923b8aadec3f9077e16d2180c6a3060156ee954819aa59f04f496791e4ab6f0b5cadb55b98476561299fd08d019a032c24180990c3a4cfa978c8a325e156de3629182866704c41788332ab6b0e6c1ee83b0ab6700c40698744a0fb41f43ef55b18d721b82ad7c48d0d6e13123f9c6c50a3613122bac5750fe61152884c8a30ce61b6c43b820f221145ce1909173064956b690591f5088209b42b1935495b71a9c3568adaab573a9c619844f1d5d56a634a84a2a563036c97942f584fa09ec70842799836304413c8c3284831adc48941d386d2085c16781ad0d1e17bc43d887910e620e43d487bb1ea23cb4120950b05ea0bdc1a883e903ee04c40e94fe9914619e48188fe89f17035c06e8b5a823704b408d487f9f164ac2277c7cf204a207c43f84ef0b761c0aad3c38f0c3a08a4154535f84d209bc0d081caa45f17dc2d4935ea0e3228c025907085ff228c35182ff245e19fc80555a58b4a1912ad1c03708420f94872507f8d7e0e4483f46dd8836168c35c872f00320c2c36e55558c2e030c42751678d1e459aa9bc6a31e8d52fe16791cea96b0daca33c38928cd525e3579278a7e718649f95467843654da463c36d118d514e1c49176a7cb3d4478d838b0cb94b6e63d8cad0a5232c296ac043297d480e35a85a30db5436e34a873b0db54316201850521cd416e02190c49b6f06b4a5a4d778c2649e22b7c5f70add34262a1905a8b97134c35586ce89d7406c2e584ea99e717c46db4ced82ee3372673cd5f05e635da668c6670ce6129a252c67f09492fb66928bed19a1324609a8c9096d71a1486d495b8be6514a3b3c08501a61d9c38348d18d8a1a8c16b93d2919b0e2c167836b28cd1ff602680490bca176415840e7a61a113c3fe40c9819217ec06492030bee4b544688d0f008a339c67980c90bee3de467280e716d61084466895b0472155467686351a3523460228ce719e603242fb8f7919ca039c5b5920307e618ec319949719da346c68482390aaa2342679c5fd0191039e073804125562f3a073ccf301ce2daa679d3e5046655540208bcf008a339c1498ced0006015411c8ce525220ba417c8cf32432319a073d3e5046655540208bcf0192014402b805501ce057c6878d1719ba319c29392daaaab33ec0228ce700822f3c1498ced27ca03240208bcf008a339c1198237047633945b58f790c0247ba9f2c041179e0114673829319da09d4000805524b6474c5b552d59a122be61f89496819301045e7804519ce480c57d8af9019203ac07693e5053a0a8c2f392d50c914f960208bcf019203b4075807700f2011467392032aaa07942bf857d0c9103260208bcf008a339c9018afb2b46032401380250132026c7bd93e507a5568e0208bcf008a339c57d8af926ba032a952c03100824a92ad0ca052b3f0e2c4f852a382d604a49514fc983ee3f222c0c6c90b0101663b6878b00b156760708194a33b4674979559b87be3ffaaccc3e31ffd4b9608a876d25c955fe075957eab2f00243aa41d381fe1d52005c00b03a5411e107900488db0fac236904709b9565625687c4ab27051c89850fb8d0e43eaac8c4251f3d023e047809702cd563e29192d0ab1b07ac11d827b24b5562e1778114a97f049ca5f55898276066aa50c36d0e092b2634585eb2941297e09d91908ecf1d9c05249b99592297c0a389b8ab0f012c02784caab0b021c06e80a4a69b1e2c3b6934cab071db498c5581810a0292abfc29721b955f621280aaaaf703440655579852e3fdaabbc04503de1d3aabac23d235d55ce55081ad139d514e10b9452a65b17ac345932d22291c3e387873ca8af4604a2b923aaae32b1cab7d4b714b9005e1a186d9002d55b610181e4aad7056c8cd556983ee038415e556785e24862a50d4a10aad3f260708fc8aacb2b041e48a9085eb0b3c1b582f48cf708140e4466b8cf619ac2514dd785de0bc46eb555d8a9655728afc5d50bb6191a01dc6a30076457aab1c0db2ac304bc0c550198c3a4062aafc403080a29c2aaec48d0d3e0b42aadc4cb078615e2aacc0f5276546fe8df88788af340547da8578aaaf36fc77f85291de9555601681e107a5554e29395518a4a3bba7a1d3cd1e85553e2439116aa9b16c42d980809dc73bc4629844f1dc5552e77b8ee7089e316a883c495220d133e35e8495099d493e230850329a2493aaa4d01514ad53467dd874721724fa632a9532a48b10049224fc58d523f126e2c61329a1187e30f86bb27d1356e6ad8dc4a7e7168c9f955058be65412aa3c0a7104b209428455458222003c0d944cf8096013c26755438d8a0b843405541880e13c20c0c38d030154fe35c8870aa7b12b468e553b81e203e490553cb827a46427acd3cb1eb154e61b68217071254de30a88c6a8ff1abca3f55359fc2197c81d55338a0a42d2a98c68d215154be0b68c348b8b121ca3f917f06a622142e28facaa5b1abc7d653fb8cae1bfa7d1c6b11f45177635186ef0bba104c9fd500fa01e1bbc27c84fd0822104c28e93cd0d7e1a02a95c1e126d93f0e2a185eb1f8621423a6c74d06a14d162ae882710f221428e6c8392301231e46393450cae47329a2cfad0ca2231a2e6c5430bda10042e64d838c3215342fb934527b133de172822d06c9102e20594f0984f309c6c1817119ed54a667e8171185d549e1dc84a6a8fb) (ReplayFast.packedGroup 6 0x5b46764bd797ae34840b88cba9af3377c73282f1194134c608b891b02d605c45f04cad9bd20bc47394c6d9a7231b41788d30970f03ac0404b7d8ac6492a5b1cb6316fa2e1c1788cad084a32ca5c3ce79084a39ca5becde9084a37ba5b1cb63170e0bc45be4c03809601341904203809a080c0404b53a5962be4ad74555847a15544e94b4f969e300c11c8b529ac735e46b182f118e957e60988139196157de663817117c50a7e14f908d0bcd374e201850109d91bd62dd86550dea13a264acdd31cb20bc464a55f58716051c87655f38822104c01742db85b60722af8c143118557be0fb90648bbb10442ee48758a5e21d438155e98cd61a02886d10d22710ac63108229071e078c8cd9011012e0ac2af1c209041e0c02920c5f1248242eaaf0d115154144361bb910cabbf0b3c68455958b3e3d12ac2c0af02cd08de11b82ed137d0be617c81c6aacf036c951550781fe559aa5ed4930781516e01880dd1ffd3d1e06f92f28b870dac7a345bf8b8616fca2d53e1820205dc0a5518f809a067c9c9518995a21c5c38c881f231d45960fd9506a0af034c82b87069f4f0e248d14f9b840a0bf2568cad1111621f4281918895a33e9c568916511163e6a7d3d16511163f3455f4f9b9f361c62568d1651116465c7d387190c262b427d3c88b232e21f42818fa6a2cb222c8cb86911fb62a327d3cfdb0e2e1c6432885b70dfa2b427cdc06f141937de20195330a0a3e6a6f2c4050c2e3f0a0fec1fd27c1250604980ba83bb07742d394288d4319cc89c437586ea0b6435049358dce52f2450c5a90c89224e2dd84e8906b577c4a088352bd1223e35b94d2906b224c48884e51276228449090c1106a24d4398888f129e20cc3568f1b288a2462450cde5110e57b44a791651232578445048358d2a24ec24690c10482334c24f858b041e0eec41a4de5904e3e9c44789352166162caf148938a0a100c44887eb0fda3f8443d889311d61a34a994893a272121427448918be25652447c035006e17acac248358e76579401a9501032e020444788b3112620d44484dc79bee37942b98dc6abdb18347d855eb8b52204aaf4c941124e579e34a9498abcb120487855e39e162462af0c58b0971577e4a386911281577624082c90c993ed67858fb5213556ee34690ccab2b00c401b84030a0a10c2839c5eb10a241ccaca55a382aa4ae2acac035006e5616345855caa9b292c1b58a22981703740f58c0b2b094ade95b82f30f321dc422448a3914655322eec8a30bb93d0e4518f42a01f228c807495191462542a61c8a32985449e4519126a79b228c9e6449d914612729e2c8a327894876451921ca753228c9d44475914611d29c9c8a32725417e451905ea0a7228c829537791464dda9a0c8a326814496451912491ef228c47b4f5391463d4a939c8a324e548b6451922ca21f228c887510d91464432934c8a324d1455e4519156a123228c848500b9146402a2efc8a30bbd3c5e4518f168753228c1d4485f9146217a818c8a320613c4e4518f129f2b228c7ca4fb991463ee27dbc8a31f6d3f564518fd49ebf228c7af402f914600ba040c8a30101260e096959492fb0f04250483d82b6431a41acf0b097220f44be8835272925e64c1897912d612e44cc4b4f847608dc5a7559f813e1052a1ac6ed28693e8e7d18fb528e1566e13a90a526e506ee35181bb0945550e24d849507b1418e831817d02ea3382a05c5fd28155506023959aaa0b04fcadd487f81b621fa951c101254500ee16c803aaa071b8ca824fc38dc63f0a2e2c6af0b891e0e1c38782a4b31a1c92c54a18dce540aa36c38d2b3d51562f994a08aa31544aa153718c264dc225cc60f097111260938448a61707a4985454f89125502205c54f08151c1e0698706a8030b8ca0054118d46504288dc6a3223548fe351923e85fb1a8c17e48b3891a22ca064c0430191133e28984ce88771a8c21d52618bf64982a05c61d28154fc61c39454831f1b9c0c74f978d463e5a7aec6a31eb94fb637193f0a6e70e34a3653518d1a4dca959c5d32565492637393eca00f1b0c80340a78cda4922006c42126a21d7c0538001001a568aacdc0e32b35489691289b4a147428c6e1522593460db44ce50a39d8a05d462d4f478e8e3ccc16792250b7a0d2a79cc3950c4645b20ddc8a321460dd435181511e8e06e47ea40b38c061a7c1df8f390376129c45183bf09263f547db80b3088d4e7e1958323020e4e7a8e6d1cd1111576e68c8c5702e236faaeccd1902ee315aaebc16d1799575624695a899af05d40be8cd6aba703f40939214aba3199c33684caab9f123ca7155c580d2019cae255c9881a055499844c7923e229c49984c700d2019cae7851d2b8b56fcae4819b2b89573e24a95c3809e012c36284ca9167013c02586b70995118e200846301821162263c51b12aa570c459897b12c61014ae595c52b9e3f6c4428fbb098e013c02581711a17342c2278d0e898f25ec459804f0092012c5e7816b09e2121c2638970ab9f012402595cd82ea05cc5e755cb80d2019c0cd55c380d2019cae1819b123e56fcae295c72b9301240258527189205c468755c79162140c45e55c380d2019c0cd892d123e012402595bf0a0257142938c491a1e05c4ae188a8ab8b013c0248daf17f2113c6d255c38c0a3c641b3837b114e4e1448155c18a46)))) (q (q (q (ReplayFast.packedGroup 6 0xb6e16d81ceab3356646dd5627ac4e370a6cfcd9f1b7d589e6ac816b1a39367e5bc84291b3d58964fc85051405370606c80e51839316662c8dc09d930fa41f18ec8aa5354a46c756198342179a9a0d3410605582606a80db16b941be8378dd5146558161aa816899cf339c53f4e439c8636c2aecc99f134626d49a889a0a7e34fc40b155d78c1209ba9f8c16101720e0a237c46f2c1143be1b68a569cb727441b78a2a9a23312c6a581771a21392e24393f09bf757646aa4de7999634bc67081791b3534c629381929997332c6a181731991332e0b790ee97bb474c0b04bc582da30e2494c92917ba05b40b58bc497af392c5eb8be502e23322655cde71cb632aa5f3c20921ed2f5e0b6816b17a52ef65eb891b923605b40b58bbc92372f9c0bb8cca85eb586469a425d84ba34c4aeb891a84f30bd413c8dfb1c6d56666a8816b1a2d2f060b981751781549e281924099b7336c0be8bf69a3700cc8324c599a363162a89c09101750b6e16d8f76991f3edcafd8c8e85b70b6c17d4dfb850a37eaa27c1b9005d37c60218df084bb34c4662406584ba01925c3c20d170d50fe66d8d9502f234aa17ac2f504f147a686391e9060a0c9a12fc24d04be179a938d23f255144f62e9913c8b9f173ca274d499faa49c2630cc611a91098e3468a30849f093c13153e7843e444a9dec09b019d49c634f9527005d005600a9598a4231a7c9084e7186de2722311c62305553756837836913b1339e2808aa69487290c51c8503147509961b7868d139627444e69271139d09461328250992f174c9f340738d1e155c0398832991f00bc7ea83aa929325245474c7199ce31bc63882ed18e532066408c8f192e0bc46ea4e5b85e239c25eacbd502c1373e51280c313dd320664782ef05da3202647cdcf191e0bcc72d4cff804a33fa8b9c17302e230c26f8c0472c093526a1f8c5f025631c266fd06925712d7e019803500622d7a5fdc02727792eee5fd8cdf02fa36620fac1f503e607ec6f84bb997722eea67fc02902ad335e2ea951299831afc8b9483b82ba20ea65ccd4902d6343a5f6d29125360c125eecbdd02e233025e4cbc919ae33fa5eac25b02c511be070846e97772fb45dd8bd502fa32e2b04d60908dd20ee673883aac4705ac0b98d409abf40a40ab41f183e207dc6af560981ca5822630c12f18c1583eb078ab09b4f0f7c6d34d61813a00ba0facdd103ea39ea0ffc04d03fe0202673cce705de0bc46b0483b907631c41768c6eac4303a4ac4561f983a34d40bb8ceeac3b464469a561b9aea30740b88ceeac3335d40b58ceeac0f14a47265063a0c630e46cd81711a0d560606f80d318954ab601992ac992355146484c1981c63062a1fc131025e049c66652bd973e56046254ecba57a02940428c3a97872ff45bc80851d952e1e0248b868027004c05d4bb997762f0c0ba81731771432e04780ca9dd33ba477c83e31db53ba61f683df1dd12dce102820b05f52d5e5ab8b4d16e539167228bf2969b037c06c8b4c96e72dcc0698bf296af036c07180d516ad392e6978bfd02ee3382722ccd71b21390e62581711a21318609a812918c1318e249848f287d306606a8c4a88df432c2378c1897632ec47218e4a976314a42928e44975b318c5d88bacaaa3581c7bb4df99bf23c14aa88db0a34b0fdc8d2497992f222f2b0bca57149a3c2c5275615832e066404056138a4e3922b08ca8f157e12e4553560f94ee141454f4ecb96f231f47658ce0ac1b267c4fc89f713fe12e44fa560b8a3e14f28d2c0f3234916861fc839f15f216841e945e18ba2178422251bb90a21a2c8dd53f5825e4fd284ac22b212a0aaab04c0d717e53b7e1ef8ede87e3013c1f88080ac0f081c18154df809a537ab02c041178d047607e811cac070f8c96a55998026055a4c1c0431305346e0b88d1aa9bf4d04017819f0605319e0b88c66a7eb04cc0938cd898cb04a409b8c6498c705c40ba8c62a5cb05cc5e84d0582e205d468251a580264c4a872c0472b3138ae09792e4976305cc5d84e0781c24a8a433c867234a4c6259bc03721c91d8e59b8b3d0a462d0221ac41f08690f961f2839b0ec537fe38f873c9bf33c042918f049b9b095c9db4d259a4a37340fc81eb1c0d37366928df903de38aa692c1ed03f607dc6ff4cbf9c1207ac7164cbb85de0bcc6e64c17a3e656d2600c1fb27e92f6e1f985828d831b042654bc3997e34940b88bda97772f0c0bd816f02f22eea5e1cbed02da05ac5e14b6996a232ec0b58bce96a334b465d8bf896972da42278b4a969f2d3c60b8b51047a3002765d4df01492ea60988754972f3b2cb018ba9083e2e5ab01c421084a3b3a765cecb173e10a477a5601983a113c72055ff83e607dc6e5400d87ca00328adc50122b557f61d688faabf70edc01753fb8be6084c37184050c2e4fec424881d10f640ec32a9152a7f7197c329926e86970db410b85f327f60d2aa73c72f29cd1536351854d0d8648f27f4c13f01ee4bc22a5c21f0a96180c2f3467d8cfa3fa2463c217118d24c679b893103a721ec41c81d3230154e62f9953889c30fbc0fd86c909c106860d081c6894b19bc2525545826604dc09c8c70a41f04c417895449bdf03a49d283d09a4303cc1fb920e852b067c14a804d07f2158c7bc82591f6e4b82082c10524e933b625680fd23b11d5e37187569977) (ReplayFast.packedGroup 6 0xc411d88c92045167613290c50b3a1bdc64d8ab08b3b099486286f704ca593c39e85151df636ec09b85291de2190c31e8e511fca3c0c07081f907de16745548ac7129e254c4ed8919152116761f781f901c204dc3638c930b3a273c1b7881b145116760fc859d124627344908a8312334fec867459d8c9e0ca43458919123a1672649c0e1154e251c4a58a9b151e400486786af090e0e34a1243299f7a193a132c2652c1e1bdc84e82651e520ca454a8ab313a2324c35785f30d1a516493c43298de2088c28a8d8b1d2e3a8420b873d0d8e3c3c74886430c563404194913ca13b0994b078f290dee099464dd12b13a20dbc649ca2b1036058c39e8c93094205a465b8dc30872474c64d8e2a9e5309945584a47880a4274a3b426584ca145487e42658dee09944498c9302c524c6514836f139d099649886fb0a061bdc39e8cbd103644ac1328a2892632a6c56386af154e32f437b8add12622b1c39e912b2436276455c8a8f288a10144448ffd2656280a498c5151127370c2928f0090370cfca6046f78dee296c44986f7126243145538add15362b1c523914d14660b3c40d8f2914fd206e24386af2176100c40d90e71a12183430a8ab9157e4ffc501514da18e291e39e914d158524c64498931148d36166c385231b0943f66c585251d2d24c644986f7126141be89c81630cfe124c248816906060244a274931997a2a9c5638a9b0d5e121c498906f218e28cc8378ac724362ae42a182cf297e1a3c50190df00de2afa837c73d2ca124c65538a9b158e32f456e89311e53121c357921b1572431c8378a33282e0b3c5018d09110e3e9a498ca9b0e7a24c456146f79126519c7948a4f14a22974aa7864f14b21a2c52a86f72482486c52546f794ba2944527864f0d16295424386af21fa1facaa78a590dee159c90d83ad1496100c21880a102d13ca6a338f29218b145474d4f29a8ce0db47948aa9153a52dc4ed90c5090e57ac55d868b0bd649bc54850c58e7a45345624f2986d60db4a338f291526273c51486af218a57ac550868b0bd644548ac887307123c6c4fc9645a02a5952862c73d229a2a92794d4672c9e1cf47948c6322713ca61b58a271e521a2c516921b2a9a43147d786152c8a01bc4f7564f8a2a3c12a33ca470a062aa4b278503197a2a4c357965324362a842f5868b28ce49e44fc860d2cab01bc551565386da44ac4e756519d3214946c7564f8e7a140c5528a931263134c28a8f009127594486389312c9e2ca456e8a95153e294c5598ab114561abc24382cf0d1a19940c7881f11261c12498d6512c9e28acb078a5315622a5455986af297e27eca0b921b13a224c4555564fac9e593454a8a9f14a62acc5588f2906da1a2c4e8912715555946b28873d0a323a82b28caaf152a2a7c5598ab12a9e593eb078a5315620db489589d0ac9b2ac4529836b1455521e6518e6705e23782a1fcbf902fa3372680c62b1a014fbe2e985d90c954eae31593aa9ac30e2c6b0533f911220e4784d4871e59358691d8f35232d3546076933e9a47186c9d04d1f9a2e4fbc6a84d018c6e179a674cd0d1a3e15cc6744ce79dce3c242b98e26997b339c281850714e92f6667f8bfb02063582535c5fb28de402a523ca5b0a0629424f4ccbd17b205c469149c78be634024e1c717110a3ccc3a389c713d2170c1a589c293d3291c91d89e8938f271c5354d01842e1d32662ccc5287d2f365e6817302e230ca5e6cd0102ea2f32662ccc502e605ac69f4cc5998a05bc680564b9a1e05cc758564983ea4a446925647870e4d42b22d015145d4cce81293329e0f314c0b68d50858b3b947838e2485870b0c1628080ac871ec48c45641858e0b2404048758be2141c2308874ac7f0e2c52d46f58e061bd4125563d8a063cf286fc6e50d5a437c80a563ba3ea192279ecfbd1e7a092aa92c60d2a493c5630686ad1e2958e62f594b4a39f0b3c35691ceabef22247ed51d18bd6274a850c6130bea085c91d91d1204a19648504d298a0614aa14dc0eb20d20a6a66ac16f1d890a6614682990bcd33266dd8d1702e2314a661ccc3199205e40bd8bd299932f940be8cc8998730e468381771a852f7e1cd83dd07952f1e5b48bf119aa05dc6944b6996d22f7c0b88cc296d305b40b58bc696a32da4afb8b50ac6f3de41be8304ac5b58b458354d5a9aa370ab1ac233070558ce9e68324801b037c006539f8cfe4e7a073c3df01cd502e012940aa75f4ebc6c5557d81be55f2648c12f19212da60a18b68a8071b9ca0151bb8bd646eaafac5032be958c607a925eab670104ad9433383e60cca08ec127023931960978c64969b038c5a641b183d206c217cc20705f1542609d902a866b542419a4005806a00127d2c61d1f49402e33f900aab5b180cad645758c1e15d2073c0df01cd233634688cca6ef17949bb4da787da369ab17cc571b7e05b46aa562d965e05bc5804e319c6236eab15c4950a2613e2ad0d5a128da0e1c52e52e5977634149724c3d808e010461e4dc99c520bc46e450f7996e43dc73f53e1811a4f828cec0d717ed301e61082f1180d43de1788df49ad7037c8ce4d5d81aa038460d41f183e235740f98d6a9fa34a4487b8322838307049084c9b81c603546244c9382aa146225bc6af0e263f4425b42db840a0b6a641cc9b19260bb46415629825e324aaf9d5f32571)) (q (ReplayFast.packedGroup 6 0x107c239495b86da256aa7ad1ad02d14d360788012997b32f4b0750cfa69a06526d8ca5313a20db45584bbf80da019c2414bbd920623c41b5894c85fb082417e42f984c20be25b4c2511b6127a612b925e92532da45de89e9125207dc5df8037219d216650289f713f221644ff5301927225142c6893e800b08e400252058c3648228f9d30123e64812a51c9b31352134c4d654259d6614a475d53bd83fa0c82314c62929e9368e2fb85fb0abe4a643264b6992520f9c1ee8b691b452efe09a8bbea4433f542514f678dde3d9a65fd425197d382613d8e089a5f34bc0ba816f17c9336628d92210a3933369de85e697d317dc9454bbf825604e466c49e993d22efc5f4817719992efe0b6816b177d4a3ea51832483230644a194d9986424a3c0f24c37986e34146cc564f9d3e3a642918e92a4131934904864aac77123c89a563585e20012b14c64b2adb193430c85b4aa8b44d41fc84a09dbf0fb41f58edea90b1b141934fab8cd652120d0c1a11f56073aa27c54b2521506624684c8a7eb07bc87252d7ac1250645bc47a18f421ed28ceccb51cfa0bc46f942878c2a0a1a844cddf1c6e08e45c94ef38baa42226c3c57d2ad910de21b93b09af70e6c1ee92d7079531e663c81352c5131e66be813118f135762d590b2993312342654c65827204c464c4c5f98ca317a133c25304ce179a65dcef307da3bf2648cd5d233931be019803518dd317e9fa944f025a317a63bcc912a8a35ec098813518ed31ce65d8c730266361a607c0450082303a65dc137025e3262646ccbb18fe0bb464656338412071ab11c221212158661f587c4a6bf18249af4601a49608243009618a90b10f42504b6b835a17bc1224855a03a2dac43285bb10a94cce1c493332909063e243818e96c30bc45b048a18bee22822d7c6930b5e1b82afdc5450c2224d21eac02d07a940d681a83d8abbf17cc7e555c188f256e62fd8444ab1b17c44e4555789e2554e7a78fdaa52f4a5ca3850df8a8a437aa98c2d706011ac635786b115811ec66e287b1233d54be35391a2aa3307449b654ad8c0252b2a89c81f10fa464aa5bc68d19e544b6248912ca95b0efc34f928aa947080419547fd882610443fe802e8aeb0f242ba45c5859e1712a35c6190d8616949aa83f32635410e42890430dfd1d5e34687569f4f08a4a354f358c3a0b049d04d6d9f4e3cd46b641a7845a0b940d353378cfe4cdaa33c5d30bb2191266ed09d20791b4666e86d11b2d300e6019632a8b30214ac6544f98ca4fd463b542583da07dc7005419ac12034c5fe53df80623ffc3a7877116924f7c95782e92c694e8e0fb80d717514d16032863b05320b2a99bd10f06c913f693984fc9acb35f463c82f11ac94c8e10381c6a60b26d44d489ab134a54c44d052fd9536293c1b58a26a2a326744da836f1341152e2a5821f22a14a8e0fb925a8b5716b42d580809b870004001814a99ab33546e15247a11a18ec31793369b6b36d40b78eb6a48308ec3ae95b8a47b174c2ec8648a44f03dc7ad51d1808e010461f4cdd8da233728dac4a107ee44d28c2d0f51ede4b1a8a6c5fb2c7543f61fc82029de70fbc1f58ef29d6b0b5c7bb4e91834a0a2c1184cf59d223ad25e5cbcb19e9439e14c83969a0709cc01392fc998f38cc615827b1c19304e022804118252f8e5f1816f2a5d2f8e6a0817517c51b466819623198d1a0636b86d10d0143162e79354a13b17542ed86489a5f34bc5fe817b1b352fc6023804117e1340e0b7816b1a0506d60da81a699b726844da836b1345319e6338bb4986b30d468181711b2d2f365e68cdb283141be03b81caa04717ac3459344a0031a34167874c9f7b4c8c0bf42db84ae0b6a1d1c3a325313b5676a8c4c9e533bfc68c84ad1dc93376696817919b93c3e07192a28ce319c433c83249dab311c2948bf69b27036c06a8b5a9adf03f4a56476f8ede043a6b6c3892019111e304913d1fc6111c11282212bf52ec65d891b51ada148c6b74d8b9b26362c29185251b21022e1f18ed48113022c04488489e071a8c91e4e9785c20c9a5e5c17302ea2f2a748cc4d02ea36ca747c0f32a253a360b88c209b7317cc8e84db18bce024ca8c4d939b163ab42938d929b173ad475785291b293616342918499271a9c91386cc94831a1c3664923a48e4a64324459d9482163451f42658cd60992137c26f0b39246637495de912724644914265a93a099237bc6f72aad14564498f0484cb09948928514907f1a5441f49c3844e53da1a5cf330e8e0d2a28ac51504ca324c28e8ab314a626b41c589c31d06326e1cb861d0582087c3e1939323a64e8a4e1cab3152a1abc529838b2456270a649cab114a659341b6906f13a1248e74a8d890a523a3a2cec59d1b7511f623e84770101248603e94a29233361429285271d19206e110802e8b3b3bc42948efa8a2b167428a851d1e091ece247851d09f1145628a82648b3b14742ce479d9d7614946cd46f7aaa636e42918db08b3b09944498515abce1cf2137c26f2b8236d2137c5250a4e3baa132c2650b3a2a7c5598ab114ee3f04543426584ca43142ce82650dee14543788efb1b763c1409b85290e7a3bc4321863d0c5618dc7288f0301c207e41f7826f10360af6079894084df0d2411982231eda4e2415e826f012a1ecc8498d21082a1e7403f8567005a4c141b8481b974e) (ReplayFast.packedGroup 6 0x1cdc7278d1b1c9259ecad78123027a322c19b8c1d01aa05d471d8319197e59dcb3ec5251ca559ee1f383e11c7a39041cf91b6acef00cc09790649a3756bc09180751a3638ec0b781751a6a42f460e4d1b9c9e0fac29495af024604f409783191c0232fc02280e31a36322aad7c1031a6a05b460e81851916008c72780cb019e03b4724852907d656bc25592d0ab5f21bc2a0851c825f04bc6455593928217dc9b554c3a55642349c391eea0db01a403d807d2c290ece09380fd25aa043c0f387710eea3d7c1f887e3102a395c71e83b30b2a41b295ed1d317053f9621280e69d97560495e95811d953a3617781ed2559342e08f86c509912f3e6858bce90973a3467844cd88ea0de47f280b9099a471c0b444cd88ea133411183791fca212c0cf81a3017205a4a8494c2a9a70de4a0b54c3a3f20c9a965cf051dee148c78051cb8a5239da898c07d2055138609c84e088eb0de4111884b1fca081405c9131032e585423a918787761102898c3792255436e173814d21ad133611183790172530c8e54353945628d430a8275134245e41c680c31112221444587ad0fea3ccc3c29141144650ec50e839704360a2466c912303a2050cacd818306a6147408b82cd09991c0620285051f82436c51a8a2b13421c040a1913109da28b440f94e710fa44fc5184701a1b628aca6887f11f8228d48a089ef230e28c4a73872f0e0228b4ac98a1ca30f436c51594d10fe245044f7913f10e63f848ad919b1439436e7e08a352116289c85490ab0d1628c4a738a2c916709741aa93a6911f1acca694737a3a64d6c0b045b186ca056c9294241911e01cc39d86690d2a12349658af9048256ba039c073103216c42d9873b2c2a5402039d0db0d7220642d4858b0e7611e48c38737003e019cb3b833f1f26570429c94070882482c9f788b3075a25e428f841d10de420c9d9838510960d9c49c88d9120623c42f58072acef1ae439d8bfea1b71ceca8088190b6216ccb0a873b2cee436c8eb861b08f214e44599679abce147ab3bc8190b6216cc23c873b10de0564b0a85391166400c28f50db81de20642d980b9059527a607889e8903347e486d40c582aa57ca005c7650eb2002c06246218c4215ea3d5d143080a20643d54f55828e10147aa4b0d961a4baa2c8c3c50b2246caaefc6e32bbd3b4e0258ed2a4ff186c93f567585be435aa7ec4590fea53f2941d40f03f9336666c9282ace71adc9e956718b3e42049489314a7cb1a4453e869b07022724a17837f06f6288c5258d6113494a7e1c5836b27ca170c43988851e6113ae28184ea999b444c6664ffb8d6e1a54787c48d2bd1202640f874910124a7c296852b1e1e3feab37c5f30dfd5636481894d06da232a9c6c3eb1c9d206e801814f271a089440d51dd825a03f48ee537594a2293c8558a4a941f29441b689ce9377283c4dd4b078be65632580d37514b92bee57d8b0702d62c02b2bd6571355335666a8d58acdb19bc1915117a22e29f2b35c36b145159a614c864aaccf17dc2d58644a0c317dc83056659e6a598e9c3908d207d42861b490a0acc30e244fc565f871a27e2b2ec38d13e5596e04d85e6acb345f41098f22a0c308442f3433983ee418419c42a5a14a0a9414f4f67864e0504101466b8cd63d9a313c66b0c4d18a63358628834319ac0d04ccd8cd6333279dc66b1e751806335860084cf19ac13353458cd64d12340c66b0d01439e33590e6a48f19ac92349c38cd6270aa7bc66b29ed097e335825e857b19ac15e4d018cd63402781c66b1e052da63358b6897b319ac5ec42998cd60a62975c66b25d501963358064a4e319ac93842518cd60942127c66b049d42563359094853f19ac14f41058cd6041214ac66b052925063358940a59f19ac96755b78cd656da83ec66b20f910f6335843ca9e319aca7842598cd609626a8c66b1aa1479633591e4a86b19aca1a48d18cd62342a9fc66b2a7d3d0e3358f42a7a719ac9e951618cd645827d2c66b1f49508633594209ecb19ac7b2409d8cd60272a0ec66b28393d8e3358f62a70f19ac9c3535d8cd64d7299ac66b2669446e335911a812719ac04941098cd60422971c66b25c53e063358f808fbf19ac3ef44c38cd6130a8c1c66b230545ae335916aa47f19ac91f52678cd6499a168c66b05a141ee335907a90e319ac4384f918cd63e427b6c66b1ed93dce3358f728bcf19ac2f35657934a3f044d349e18be617c44f0549f8d4606f42b751878bf649f21e5c39b0795334e33591868b4317542ed864489971874a4f42418cd61adc6698241259e16842655611ac222a6ab29c5f70c91283e38b9179232e283a4ddc9bb0e2d537e16b83269413184c3068a08a8571a343458a2ca7172a048988aba98f7537c9c54c6798ce31ea14dcff70cd60a6a6cbc58514ad34b618c9475072d283e3578a0e93771a9c35789ba97f31a9c8df4be39b2e2f8c696817b17f1365e5f18d96863b19ac18e539f854a0e5a999c66b0dae4b3a697c3851a5d40061b5900089fb185499944fb89fa13ea194c503065132ee22e8cba9bab0d246ea51e98ce64e7a21bc095086d302e35c91e88b8300c460545bfa85617042df51098cda44224c1c3e11305402e16e900a9077056441d4dd585d23752463c5f3118d483e0f9920e99db0f84676550783e6541ab28c13b2461490606e9240ac1f))) (q (q (ReplayFast.packedGroup 6 0x12c5e982e908921dc4400804d182a08f4606804f1886154c2b18c5d03de15cc1f185968797012c5e9804d182a2d7411e83dd05d20f2a1eec04b17a6013460a823d181a106449b43cb809e310c61d83dd00962f4c093814b08921dac3b887750fce1f8c40a8c51095a47cc26f83cb246656d211ec23d256d106661d804b17a6049c07e804f18860e9e2a9812f982e043a02fc367030a05a4097805f181a24dc035801f038e013460a825700b207ac0708bb700962f4c0278c43033a30ec1ee92d4833b013c621804b17a6158cb018c5c80bf012c5e98129009e310c0268c1500d201ac01a81e9033a30ec1d38bb7256e017c1198771234a550462543a7809a30540258bd316ba08f495b8bb6833b013460a81e900962f4c094804f18860cdc1ee819d16ba582411e8f9f0852315a0cecbb7009a30540258bd3009e310c034806700d601b495b82330026105cae9412f809e310c0268c1500962f4c034806700d601b45db812f2c12038460c8059074e303495b8233234a067400943a7809e310c0258bd300d2006c03582571b9a46940cec4172ba630ea097c2e900962f4c5db84490ee21f8c3b0876d006604a40c28367009e310c0268c15003e0cdc9fa8c5d033a30341d3874f03d6016420c8c3b025e013460a81eb00b2007c03581c9235a08cc5ae86411d9510662b194f4874f013c62183e118a10676174804b17a62edc22487710f3200cc094804f1886013460a806900d60cdc0f4819d2aea06ccaa08fff16ba154c62583dd269230ea0c9c3df1a61052e0258bd303260e9c0a58bb6874f064c00f806b05d20e9c6068937038e10e41308c2f0e12106221cc06b05d2007c1d38c0d038e064c026804b182a07b45e9812b009e310c19b8b5d00622edc08e82ef0ef630bc12a805901ba516c87283dd18ba479c61d4419977a55744924193809e310c0258bd3095a31420a5d1a7023904be2a995b4822b18bc9a2405f85e6112202cc05f1aea064c08a812f2c3e4af4645805f1aea064c08a812f1a6a587c07480591632394c0cd8e4f26ae01f43b88d510ec24bd4724412f9ca6052c02f8d75032633bc02c815919162e0c093810f0ee21d840978c1d08e64c34724841704072484918412f80be35d46458e53029604bc720819319de4d6c7278e4907c212b42918f608297017c1018d74825f017c6ba820300be35d40978e5300be35d49948c1d1916017c6ba819319de049c02c810f08e61dc4724876101ee0fcc9a5930c822b017c6ba819319de393c0968203191610ec72981151a6a05649948b830872106208ac05f1aea064c6778e4f025a080c645810f0ed61df421d84ab1caa016428b84e502964f8404181148877322c02f8d751c9e064c8ee8cee8873017c6ba80f7032633bc02c84ab095a39041f990f52591106672484731839017e727805f00b259f44d643d58eee4aea1d9c77f25cd0bd61fa8d870afa0f52101c19319de03f46454193991600cc09d80592c420cdc60e81932b1248c406880ef061a39245c18e2d0262394c18c9311197e1d7c9c6875283270164b108c1d1c7604ec02580591632064c0818a5f246205640ad8e531c6a080c17a8ff111a23f7466d91c32b4209a613485cf227a152a17ace351ca6016458c8fdd197a56dc22391c284070b7c386835d224a482c65e41939c7634d40bd813b00b248c44d68e491ca6148c727405980b2393c0998c8a80b301647274115a5da307202ccc8b1ca601646778521022a04f40c98d750a7a150402f8d1b2cf63e3482a80ff0765064e72a805919de04540198521163214cc9678e4907d6064c69a935701fe4b443b6841909562e0c93a802906223804022878f0eaa55dc0f48e570876372a0c9c5331c9210e417a41159c5a080c9ab8d35022a064a21cd3291b81045608a82ef02b638d2213c48d23690bd602c8cef14be12ac09d81031ca6148429993171c924ca4b00846d084a04ba0c9c2031c5a00cc02c8cef0a4235d429e854100be4d6468d967b022a000c213819304131e34197880e840714843b6878b040635d468d8426840738b43838b830a421dd440a93531cae1dc43cc805919de04ec07782f51e8e0fec829820303ce08247008dcb008a0bc496692c1235e154c71e823308724daa7a3c2f500b233bc7168707170614843ba881526a6395c3b88033163239241f584dd095649d48e983371ffe32fcaff831925a60c7c7c842f58e0e2e0c17a8e490f1f474c6e047078eda1e2c20c878f01b61c1a3c7c521084e1c1e17a8d74884f017c0c644198eea20543b887611ca6016467785211c9215041f58425027613747a383b38956587202cc3b300b1031e9868707018e021420c84271f9602921d9c3b319151cde03f81e707a20e6459b43b38e6e34d4729812702020bd47248521021e1dc43b08e4f07d63d8425584ad1c8243d471e841f1e8e2e0c07791d31b8241b41d947379916394c17a8e492652307409380fd025e11ce8f1931085eb14cc72a412f82b22e0a02ccd750a42322c094805f00b247aa02fc18500be0bd4b0d935b1c924e3404b957b025e394cb098737032a2e0c3c784250fc211caad7c02d23cd1cde02f818523a6586a02fce551c9e59f47278737097e390464580331a360f84023812f00be419268dc0db01aa2e0c8e98c1c80bf1cdc255805f1c9d1cde0c28d1b1c92) (ReplayFast.packedGroup 6 0x55c4b1f8a8f2386448c29083670da611844a686f90a3a111a37cd63f08c214842ff8eae8da70afc53f426999b60afcab8963f151e470c29083670a4a148c26384470a3a17fc6c8826923521e5c61845ff8dde0e5c79a938705821cf42098411247a1b4c1ea444799363ac2217c2bf14b50d4e20686090172448c2178f94857f111caa685f1057e55bc1a9836b0c36470c2fe86e3149a1124b2684610a0e17fc30d91c30bfa2ef41b38cdb0df21f0c160856323a640f413593930c461c7c9cc83048df3293437789f1199a030c6238c53124219ac12c45ff949a10045de91c30422179410f82211f2a27c49e290d10c2e593466d914101861fc45758f20888f0afcab7861b23862ef422342bf86a60dac34691c3046629342ff954d05060afcb2645cf8c26030ca7e42bf99b629343888bbd0df227c41cb85cf057d1be61b391c319b61be45268bbd0dde4e1c3e182c10c3a158c8f891d328ea4e4c0e883050a1a4ffc97e8fa314ad1be61c2826928d90a0e2f886130dc6141c85b887b10e621f43f687f51e361d247a68e171fb64474389876705061964a2845ff977a470c1b380b9224615f621784468847470c211836704d309a481f442386a6336c52d905d23860d9cab882cf129a280c54782bf0a1a4bf4a3886af111235b40a1842323a617fa211c94d14060afc21181630a66448a15fd393004a15f2134c6ef23a609a415f90bf19bd173e8e183670b9e1a7610f82c10f86474c81e45cf86ce173c8e990d10bff46a40b245cf99b656841a99571238650342868cdb0b9e4bf4a3886af084622222e7c613238650342fe850d19b60d9c1b5954d13e24bf420080c328e22ba444493ed0fea30e4108845b0a6a0f240b18a570c3219aa211ca5b14fe280c20080c3084515f606793728ac708843e1861d23a6152a211cc330e362ba4211870a8a9717f41609475033e09aa217c62f0b9d0d4e0948a2906a628d4217964d08931afca79442f86a628d430d91c3025228a4478842f1446111e40d8f62885f289451991c306ce17c420084610a0e111c518913f10f61fb43fa842f01421f0c4f7914119b5111e5128353146a28cc3718a1d29ce28b466d842d13de086caaa442d8e5e21ba1a9ca25025228a43778a3323860d9c3888613085a59341a989ef1eca4e1c3e1954d07fe02842f884610a0e10bc3f587ed1e3621ec3898651216d10b65128129145228cc3718a1d23860d9c66d92bf281a55342f884472bee117420086130dde23bc47887ed0fea1124231845508b227bc1e180bd270e0b043e1861d2cc610448f880a128ea10b40cf918f06160c641d688f70a6624a2223ca251466470c0948a29281a553420085f119b6287495f86ef0dc623c41b384471462465c444848f089227bc9c382c10f861874209841123e248f48e9947522da4f3418d92d32bd111263d68401143a4afc38882750436030ca46870b072e4f548a18a2d15d228bc1598d82888f4afc2fe873b24fa3cd451789ef0a8a54347e64129944a336c50e8a3323860d9c2028447144e112451a87012116288cb2694170a06406c4f7881d10421eb43fa8787204a04a2224ca33088e289c50e814723860d9cafa838b1f8245ecb268fdb1446548c44490c10df21bec41c847b1459111e66d8405090e287447588ef238608cc1b381472502207441087ad0fea1e1c3808a23282e27bc10d83870c2e030c3d58783227643548ae443b8a2e4ce2094c14704360e1c3c186172276030c8a1915d22e203841ef828903060b540f5812911d6416a21cd0790a0a544a219c13501c257ba20cce4522e62f221eed37d0bfe0f021eac6c52b0e3d0a1e5d4251b350dc66cd8bc51a850c1e817915a85f329446b089ce84b3058c9778166847b1a6ca1941e9999a4254065419394a64e14559414b8e563e72055c69f005e0ee45f4405f976e052c055805f185e012c0c98bd720c60d54481419d87c23d820a5c14b184a019c7ad804f1886017c617815b17ca012c5e98bb718b614842998c4b18a20f7c25692d08327012c8ed8bd281570d2402f8c2f029630940258bd300d2019c035806d15e602ac5ae819302b62edc5fe819d29aa418c00a84f3061e0c1c781953f068d06760938f8707aa1e220c9c8a7009e310c5f2804b17a6064c0a395cb125a3e2462884ad1249064e5f280ab16ba012c5e9956717f902ae02f8c2f029630940278c43009a30540258bd300d2019c00f806b00da0cdc0ae82f902be2edc5f28bd7181a2ff462b8033024e07a40558013082e574c61d91a5189630640c940ab84b6381c02c405f809a30540258bd3004201b40558bb7033a08f402f836d256e303446581c5017225f202fc05f17fa02ac5db804b17a6067417484490ee61f540ac804f188601a4033806b00da0dc41198013082e574c61d91a51206210c7d38ef2847b067434e894c833b02ac5db804d182a012c5e9823d256e303449b806b003e071c12b805903d6154c09380fd009e310c087812f0ee230ec40091e7033a317402e85730b2d08f65db814b184a007c1199323181a0bcc47840ab96ba013c621804d182a012c5e9801f176e08f460683cb0156479c62e85730b0e24fa055c04b17a6013460a8bb7047a303400f802100d601b457982e908921dc43b083dd03920f0411984170156560406e843300b218bc12c43dd976e)) (q (ReplayFast.packedGroup 6 0x75c0cd850f002a34442278d0d02ee351a11ac04900be229c061886f11b104ae00f8955085e04ac035806d0c3e481448f84cf0c3e01a402780492a96143c81581d7117222b445b89ad079242ba095c06b085e01b430f920500d204ac845902b123e229c0ebc049009e36a402f804b1c8605c42278d0c825710bc035806d0c3e48140958ff90c3e01ac033886f059602e4ade8440825701ac036861f240a1bb4371804900be013c026801b0042012c20a812b12ee257c539896f12ea1a1420085f10a0a54cc43d887327aa3f8410884ed0c5233a40bb88ac8257012402f812b12ae22a4061886f11b504ae00d8021082a012402f812b12c21be4061886f11bd04ae30d861f0dda42ac854907912d2265c329868b103a183c9f690611325007e00f80c7885e0aba00fc4c7085e012402f838500d601b448f8fdb1112221442082990c12127c00f89950afa16d43a58998803f1d1c41c842f070a01ac036801f018e15f42da40c78e8e184c372804900be013c0268ee90b0e24ec4c7854310a217ac8b28367018e3b6c70f84511e420a044729325071e1622063c04900be013c026803f00960364227844d1a1a386c790812b0502075a00fc68510821b94217804900be013c026803f009601ac03685710b221fdc2da8ce902561d2c44a87390ea63b6c06c844d18021d443af87690f36007c11a9042803f10bc024805f009e3b6c06c804d1c3619342a2801f04663cd40d888e31b8e030c8d680c7173508d6027804d003e01ac6dc81c913a64f5411a8dc68ea7113c2b98e1e8e731ce48d9474b8b1a543c39cc44f1df1004e1e08013172d18261c28fdb110e20dc3098945009e013435386090d0a324c2c5858726011826027804d132a290486c858b0b0e266214cc94d085e477c49f84c70532251224fc4c712890a662fb842f0d0a182424f86131926162c14c449f885e0cb41c285f70092017c14c858b1f6a46cc2278b39093d0a66033804f009a01ac3268b1528ce0a641654609885e3cd446c804900be030c45344c7870a10bc027804d00924fcc39c954b1dce389c77b84c712ce15cc444888519ce20e43a385a912ca0abc4b591150d1617ac2ab8609083e01cc4ab47398e22182412096788e37013c88a8ee512e6413c4c745638cb6121c38b8faf14e5131e80a8fdb12cd10be2178563098d1b4e16f892e8ac710bc369806900ce066c024871f0096229c4998bcd1b16012402585630e1b148c5e546f9917222a485588b08d4b1234ac34589a1de234a2b1c06900ce0124025819b083110be21787391299127e027804d0036008402589252ba2521433f83d4885f247c2c486d30d4a1c4421784e50df21cec4a286d30b121a942178fc10b121a9439d9015111220e42b8804f0096249448b848d2ba2430424f930112720eb42f590e2885f1cec29a842f125a1434492442f928a3ed42c583c9202a22143a3888910821834356951f125a229c379856302aa1c3448590b3245624142178f1e8e1b233491588f08e17013c024804b1a262eec6828bd1095a3102352c73312a9162648f804f009a1ce4399873b127e161c30c858b0b3e16243528955129a251449c86130e2617ac444883919a20eb487147098c3e14444ba46f98956147a369c6f90e66247c37c86d30e12187c02795c5116222dc26788ad07923b5c23091fb11511c2630f804f009225ec4c484cf12e20f244d68c3f01864efc47046d38da61be438489330c3e013c02495bf0a0626641e48ed70a464c7237cc6f90e133b4c49246f98df2247c027804900962f3c4aa88a7080a013c024909b090e22147dd84f102ee4cba37cc6f912591c1e1c58fda8df3123c8fd802100da44d2369c6d30e562552369c7390c131c4426343dd8702007c010806d06fe52e41ee84a5239117fe19f94de8afb013c026861926d9158e027804900962f1a24dc04900962ee45eb8b510e5e37fa223c69b2931108e0aa88c287b747ec2478353a3f244cc25084c50d3e2be2155c0f301750a7e30485e7044a588a0c7c503031d061e0c3964d08920afc5de81872c9a470c1b384232ae20e141cb821f0c3a1f0c16091d3151e158c155939303a2078c2868abf1f464bf2144c61b1ec509a630a952c830f061c13482bf129a470c1b3849b14fe02e42be418784d20afc4a691c30bfa14841b386ef06a6061c10f96630c3a1f0c160826b053e02d46909475276a2fb20c3c2690a420d9c8e182bf129a10bc1a98921246229fc66d8a8f14660b3c4a589470dd2280c852821b070e111c30b80c32282213c3fc87f515721d2c4449143051207ac92085ff29ce2b0cb158521238608cc97e84d317ea2d640c392a107b6424a2ffca030c2e336cab883972a5a3f34acd8bb925fa2afc25f94648937336c21782bf14660b3c8e1836709362a3a134c2bf238610bc8918a7f151e1184134861b0bfa14841b386ef19b617fc5018ccd0436030c8a08387189230c43fc871f0e96451c69145ff8c3617f410f8f350f860b0439791d304d651d48b68dff231d126e4a686ef0286053c2238a03270e158c9594447a2820e1c3f88f33201909a68e182bf22462a3c2ff95710a42336cb1f82690936125428e8eb1072e4be4aa189491dad09a666d82bf2ae258fc8e19123151e17fc2908269088d17fe23086d2888f3bac75685ff0a3909a61348cdb057e) (q (ReplayFast.packedGroup 6 0xf7217dd5a120ee26da024c0491afd06fe19d81bf05f51e3e3628f028f1b4f945404783ac8653323bfc61908fe56923bdd42d0cc60e2c8a44773a77e14d4437476986ce4c7a3b3c49b24111d5e1f583ef1db11d4e034916a8e9b140c342885487b7150c2f594f8853f144c1ed401380260a7a23ac01308e9133600984cc8157004c05540c5802603123a5c01310351ce600996668e3b004c7f4471b80264882385c0131ab91c2600993368b57004c2d544fb802613ea132c01304c911f6009847c8df3004c5ec42c380260b0a369c01314d51a9600996408cfb004caf9403d802600f2311c0132681187e0098d488c13004c64745ff802658522efc0132219177600990468b6b004c88441bb802606ea2c8c0130cf902ce00980b285ff004c17f458980264bc200bc013002d15f600988a28aeb004c2ee44f38026403a267c01312a1131e00991268963004c99044af80264f3224ec0130939127e00993928937004c82f445380264dda01cc013007111460099124889b004c47b442f80263d4a1eec01324590f1e009910e878b004c93443a980264012162c01322ad0a6600990908503004c80542358026177a0c8c0130751063e009885e82af004c818412b80263c4a040c0131f7101a60098fb680cf004c7ea402f802600ba02fc013010100ee009841d0e6649fc38f871d223649cc01d8516809b14942918bf28077004c1bb803a8097581c7234049a39639ca01fc61b0bcd008620a87de802b3c04a9e8ee68027005401080490096004c48f8479122e019c478805f12062534346804d124a1abc2f8861324f259d401f40678092004c23c8917123e012c4a680670029017e4a6804d124a17c4309868d06d6525a026cf891f8224b2025d37f0093013401080150e22004c0348049009648c44538b51009f52bc28e404d929a017c478804d002a008448182df2336435c46c88a72706232a026c04d009e017c00a88f10256183435688cd114d013e02793f282574a7c45b406d8d4e4dba026c01300420054388804c80bf005401087110026017c026c73d114e01a4024804b24622f5a010c04d0042050c00a89332b9601b44a685030a0e24b4453891702aa240c1c58f2b06ce44acac6406d802a050c1ee838111e2232c0368f49120501b602782cf06d2085c7a5835111b2409444690151e2224fa026c06d009904560aa851e80db0054009845d009e11e412093f3123e245c492893f08021abc2ba858b103101369bf894d009a00540098479123e245c033cfc1245624b2026c01526fe25144a6801308f2247c48b86131f8217c4496931f02aa061a010c8a70042004c0348067260e008400a8711002611740278049009601340aa84f3179a0e141cb8f1100da24cc49f8fcd11161d2429581152b86249208ac4d32bce2512036c049009600840358012809b008402680130092012c035c5312bb5013600a87110a350086024804b114e3324009806900ce066c00ec5371e09006e3579118802b2554010823500d2019c399819b0e5e005439580130c7a187c036804d0036120c8fd90870e3e229c49293010e15006e034806703362ef430f801d0036055c24d89ad117a22dc44f889b117222c445695c70d0a467c35482cf031d005603480670e66066c395806b00da229c24d922b002900fe1b788ca804300fc4aa84490042007400d841d02ad008620e8020818f14cc0b0402180421afc7fa4021822a422c30d801308f2031c30f86ed00ce006c010806d0a66143c847816303220e0c2fe938700ca191c2c5897905021c244b78a7312be237448485450be204aa140c04900962f5c37c419180ce006c1be80bb02c104560098479111e008400992990941031e42394a50c3e1bb4009806700360084035806d08f2186c34885f91fba064420a85e70b6a04548af405f8d72031a01fc955007e08f44a6403f807e012402f8963135a030c43788e0807f00fc026c6bd0d4900fe14c861f002625d414089770d0a10bc4af861b007e140c4b79223210e400c7b1922b121225cc0a1821111ea0b3c2f5836b0e9900fe20b804900be013c026803f009601ac7128d191dca0b1477f83c7078a1904ade812d00b23b3c06b81eb166d10be5df80128503004c033806d09060a64024805f0026186c00c921b070a257c4b985eb0502140c4b7922320063d8c456890902860844061900110ae237447a8f3f119d0a0690d89730bd6187c4ba895f0c1e1514371804900be013c0268e251dca0b1422684510c8221ec42482110502188c46e4299885e0a62226d21b0e3510be025842f1a2a1494ae58ce0885f140c30f804900be004c033806d085e12bc25884ad167e120c30d844d2446421c9158f630422127c1e4845108a623e47e1898e893f241c4b288f30bd61d5a226c98107922582217c04f00963b8429295cb21c10a66027804b1e5108d635f83910da5004e48f8013085e013c024804b00be075c453817d29b234320ebceb3089e3aaa095d51b294222a4456881d20f1031e026804b0bfd007e10995fa8027247c00f8013025610bc024805f009e552c39080c7117a030c14c8fc711cd04ae063899a8027007c217804900be01a4033802100d601b4095823512da22fc06181d711d2066c30e8f3500e62284009895c846b10bc11a891e8533012402f806900ce013c025806b00da) (ReplayFast.packedGroup 6 0x2c3b593571d3107be06b80d91c6a3a4c29991c68367003459692cf0d4604ec0f78ea32666485a007c18d185e0cdc0068b2d259e1a8c09d8a5f02b212fc1888e99193a2e2c7458e0f02660f8400781e703de0d1c36b8ea2801f034cad987550eb2003c90f41b187ca3a220c6c00d011b4ca48e98166801b363c00681b31d3100366c7839b001a4f2c69e83e3061a3a1c1a98e99026e06343c48765278230bc046929d0622383a006c1b11d160e6c6c783531cc204d474c819f07ce43d468191d31d123a4c5c5820900aa00321f3c1b11d163a640cf8d8f06a60cdc10441b19d320f846c78137008e0e6c1a98c9d04124f2c69e83e3031a06c43c543e382de0c347434209993a082474c41d59cc207cc0ea42099b1e00cc09b90651cc2363c09b8195041238aa0eac1d51bb50e6e74c84bf1d16363c1a981b31d320f846c781370956419a1a9c0db01aa0d4c5c541b38a4a3a7a0cfc3eb036604b68db8e9280c704b42568e891d460f8c018804307ce38d40cf95b5252a1f743f287e717be15c42b985931c1e113c031419f80863a8c74484ad025a0f9c71a839b07c600c429187e71016137ca1b85950e8a036c0cf8d8e8a470f9c71a83e300622f7c2b885730b1a163c7079195089f4b0c0698c2e87cf0f8c01880dd03f21d3c3a291950fa61f9cada858d17bd067e0968e89238e14840cf92fe86a7474c61741d59cc22cb40f681f703f6383c71a81d51d450cce02390f51d150a569a1929884a7113c9948c2e83ab523c981829483670f841f38e8b073e3a220cfc4291d3d046e6b591e08203011c1f0843281c3176c1298940815312341a9409181c22bd405485971606024457281590201024657a80e10152165c58180f701222bdc07e81b30086226c2a485470e86020c04280cb15cd02a60488af715ea03f459380a902361de40488af72b062bd2080caff01222bdc021889b0a92040401985470e860234573808325d90386593809115ee038407e8af481c3038458181b3164a0fac0488af7008615242a380a90a462bfc2cc8ae703aa067c405873f010a0cca2cccb2501c22c0c054852326522bfa291caf507d6563c594433382b22b920eac5231651038659283eb01c614a457a80331136038440a80a909b9038644d879301c20632054c1d51642024457b84ab095a02a20eacb270a86151c0ea83328b2f024457b816b02e22bfc9ad8ae681c3024457b8043113605ac0b8817315fe2b9c58f957f162e038403181f703d62c6c1858b0e83ab1f943ba809115ee4c6457a41b380662bd20d8c76d26ad067e44d84dc815343d4591409191362c9c0488b0f015204f41868b1f29922c840cf81e703de07ac5958b17075210bc07a80eb01e22c945818ae715ca14a40ba828520ad067e57a803329922c840548091161e0114593889b0a9215140ea87590f46067c10381b1162e06cc59283eb241a1d4457280d923a62b9a0d9c3f701f241c20d8c0a9033e081c2a4854501222c3c0ea87590f122bd401994c916420c3458f8045164e226c9b38b2507ee414c8388b0301e603b45728ae702ea558a0cfc5490a8a024458781d50f3e1e54a648b21015204f45938543161606c4119819f07d60fbc5928b2b085e083c58b91a504722b920cfc5490a8a024458781d50a8602a43d288290f462bd401994c9164204f4022889b0ea203442ee8597165502a60488b0f164e15242a28b1b03da07543cf87d30152166459040a99636024458781ed0a9215140ea879f0f2a2bd40d98b0b1d6a2c9c3d28829033e2cac3b68b4911362df48f38233005a494420b80b9021e2b9400480a8836715242a182f1036516662a3854306670f9c1d8409186222c6c18f8317164e2bd475a80910f7a2114a648b21033e2caca4783331615067e2a285430d9207ec1f7859881232bd458d8ae30a861db43ca920f1616067c182869f2bd2019c2468af5164e4d5c57f8a5f012205a244dcb2702662bd244ac9ad1356140c4da488f975a31d242fc293269d215e559838d071627ec42ad19b14a5213e04d84fe8f6f55a43db959c908f2e342bd8c989043038c29383ed1802426240dcb6d16ba05c45bc481987164282330c387080a051ca8d865f0ca6196433093c6901f0e2c46348018172520c18287f98582087ca2547f788f201ccab691d6881753c42058229233618741c7840f029a511c0174407880e102439f47438e864ad23f1c37927111f5634d943326fe013a026c04d188a149c5fa47ab89260b9caf4479b9c5e1c7c7194731864243ac19146dd8d2a1b7459a82e105c61822396c5a92ca50a7e14f872b10dd0a7e52d829f14a64efc43787310e5a144c4d18507227e21ec439887d0fea3f843a48a4d14a2100423095230a5e05b470b84570c1e0f0c7888a568e5b293c396886f0e631cbc52c472d853e1e6c529429f90de1cb4398829e8a234f0412e40a78946029c25042bf8d0a134c84b429f882e0afc52d829f14b2105c9ba42bf891a14441a9429f853e08f452d429f949a0a7c15f8a530a1e123c20b8353149d0afe14f8a530956143ca7987330cce1aec81a8fef14ad0a7e526829f0a0e17c43798a5924560afc381887b0fda57f441f429f8f360a7c527479b8d0a134c84b8a4c8deb140c37a41d9890e437a0dac1d903691e664d9838b14b11e5e1cb95a11b350f760138023015e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ac92c90011362268435d86a3050257a226fc24d0892144c4d4850f135a046c4da89a709be00644d982bf2446269226fc39104991126126811b136a269c99c91fb1366269426f89a9057e11244d644dfa3f626941269029023626d430d848f0d7a138c9368575135a0e1428393bf09bd013e02788c2849b09344da94af0a46269412689b526fe26b44db89a70c26579c4d98dc511121fd493283c308c2123c4d4851d248a4e3c81484f9136211342ec952a8a4709344da869b26fe123c37791fb2006538c0a983b707aa1472126c9b72bce26cc24786f30d0a148c4d289a71b8a222441c8841219226bc2f5854724ba545ca0489a9075a43d4a8f85571362162c30c858728363d8c0f1824d2a76507a2a3c9b3136e47ec4d38dc5110a1d1c24790c9135e214437986ef0a3a488cadb81868a4717c4af389b30de626dc4d38613263e0d9c228922b030d138e28680a889bf49fcaec44d182aa04aa256c21704362674a0e899e88e714cc29a83bf0776063ca4487f688db56bc928444f8e3e4cc497b42ad845642549ae82ac886b0b84a24442f9436030c56943fba0260e5a1e9c3d31dc50fd68fd963a85e7375c6e882f31cb90fce6448c8704f62eca030c06100150fc60ac836287c70f8c74d43e7a45256a21f2c8772b510f8e65982ef1cf10f7629e8264807f1bb401f42718bfa09c2053c6950e7601cc05391f91f310ef65aa8b6702e22dc20ebc1d718710ebe3529460809b013476a43a790fa0e6e35584d310110e6680d902f22d10d4e10b836d028e3d5c2758351103e195c43e94548667051c8cf82f59eae21cc7f084ea85bb46244428f3315a2207c3bd42db868e4024103826a85171ccc8eb4285a1fa17741934253841a5794a8082cb0bfe02e41fc94d684930e0c8e1800a841303dc2da41f380f201dc07b80f52c5107be35192e31d6907ae704805883ab03cc2c441b59e7e20020d9c61d0a9506c609984dc833f0b7436940638d3e018a02dc07f00b503862ea80e0831b1a1c7e2416b8e220bea0a5c37d07b9004e33b8012825f0f843ab412d844206d2093c6f10f5504762468d0a823717e40a541118cd23eaa087c0450b8103f62d7830481bf4a349958d9880c70ef42d58f4480c332d41778e7c80bb39a475d86c91d8d016e34f83bd25f615b201cc48d23d100c66468c94801f199cb36400d85263fda005c00d001e0034068800b219630ba005ce99001633f401884ad1d1612ac006805d00b6327409380d901ae3a4c71a83f324d6063c320857123d63a8ca1b859a806300340058cfd0062023461780d302ee037c5c540319d32002c67e91dd19390036006964f0062002c67e8c9d01fa049c01c811b1b1d00e6006852100723a2c1f98e99001633f464e80fd024e010c59680f7090617ec20b80610956134487a83d124d63dbc74483990c321cdc59b83af0bce017c3f2813f0eea398408881f703f60ba43e38e351d460924300406180723a2c1f9800d0a4203dc2418417006230bc0058cfd193a03f40938867021e05dc3b88d3d0ec24c340c64039806200342908e99001633f464e80fd024e010c1f084ad0eaa018407b80391d123a640058cfd095a0f8464e80fd024e476490a812f082e16549da8ea280c332740058cfd2a52219a01cc3f700c100c600680311d1600e4b27406183ce075409f805e80733a640058cfd0a422cb48e98d5117160fdc1fd8062806300342908b2d00620fcc6a84031ac9e0036006800b19fa327407e8127021e1dac3bb811c801b3a640058cfd193a03f40938043095612b4745810f0ee200349608030801b002c67e8c9d01fa049c0878775102a1dc43f08e99095a3a2c75084ab165a0184271800d1b1e00e4730943703ee07b41fa8e351c1e3dbc17a828b0c5100e603081e7027e00e475181f91c6a03d48e383f10a663a24749960f1d3d00e609f800b19fa327407e81270e3a0fd47498def007204b2006c00b19fa327407e8f8d030a002c67e952902d605cc69e8e87001a43420c6c159171504b66178b8b08e63a7a08dd52925d10036abc82a1001a016207dc7d32611037e0ac8d3c806343d4744400f86a6363a006c1eb1c1d002e750800d0062002c5c580df0235002e018800f00163a2a007c00d0276474c98b8c2f00560364096400b81f63a24006800b1cc2003c69e8c9d1d323a7c09c84350237046c74940fb801a002c730800f006234f464e80ff1d3203ec71a93570eea205409d811b1d26593c06c9353185e3a8c1fc8b86823714ccb2840fb993a014402e93a3011a30ba018ce9900622e2c0078d3d193a03fc0058e61027203ec745804707c21d540fb81f303aa38d46ed8e89074e0b6a07dc00f1a7a03fc00680ef0016398409c813b23a6067c19b875503ce07ec7af8ea28063002c7308e990272003c69e800d027600c474584bf033e4c5c01580fb193a46dc749811b08423a2419981d50ea900c60058e611d3204e41f08031008e06347ff8771001e34f48f08c9c831b003c69e808700163984006813b03ee07ec0ea8e351d4606c42178e92801f002c730800d14be12ac25f8c651d1605645c59329185e0214069800f2ca23a7c74c8e932c9e1094129846c801f3a641f08047193a00cc7308c650a4214cc3e28e9303aa06c2005c3111c1e0c34743818d185e003c69e817b050a00340f781b3193a) (ReplayFast.packedGroup 6 0x3ccc1a68143009d020e00c8f4907021a2417489c50c46020c52a81ad042a293c269901d031a162c52b858503ba56841cb81cf0faa378210ac69b091a4cfc6e28a4c810700643138f4907021a6c4e2862311fa2404198832f0dca1a2417486eb0c02222444287ed1f76111c17c8637091a1b142a890c92bd259c45f48a4b05c6295c1d68501080641d42fa80ab0a8a1834424842b0862122c2448083042a11a4a344637949e407485d858b21661e32313c4471e920e0400c86a70d120be434d949d06ce4e144e286230d9e134c8998a4e8c471a9c435886310723c6c8be9197202a27c452b86010b0a533ca774601a32e40541c582fb27fe295a2fcce7d1cea10945c445dd9e0a3bdc20f8ed08b8f0e2c00c45c5828e00622e0c61d2cd110a65c48e7d085239aa2dfcb6116f508fe0d68f2d27ae08fa2dacd9713e116ce2cd89c486f70dec52c45af89fa28022cdd385003116661c581470b89165e35584870b8e54722cac6ab0d120b3c7254593840a3f422c7c213043627122c4d51d1e9e54b22c3c067292513be12587030caa195c2de84ef06a115d6167868910b915ce72f871f1cb115b614f89f08abb4c4c2504437a55605a2133c43704cd152e36c92168a9332e4687964b02e255fc624404b809635ca2a3d24b2082191a297cc23176a0bc460445238ffa13fa27cc36502ba0d72279d1010172325a264ca051fb627d2256c6250c62179a1eec5f51e49070e0e1806300bd0efe11a86a30a8244cc01d8264846b12b411a803b077e0f7426480f71eb644a2264c3bf007608d425683dd05b211fcaa885fe895b0efc01d84510a3d08d611a912888e742340769421019908d611a848108fe0aba11ac03b046a0efc13242358c6e00ec11a86a30a6e1c3a1e2cda309410efe37895b686e31cf48314345845e00ba11ac235068a44a2162c63d2b6108d611a85b30d2d08d616c86a30de20dc435b8235058a59ccaf4849708fa1bc40a883bf082a189a1dfc6b7077e1b6a1b8c3712672126c9188264877f1054680437189360b6435186f10a2e0f14af486b30a390bf610782fc8677082c7cd42bf84f6389a07cc0f924bd0abe19d833d00bd0a0669783708293349c49d411b8bf60efc85990c9293e18f4a3780668033046c0a4801913560a042fc82af29763c6439a89a106f626cc34489a30d4e0b3c7eb85be8503052400c89ab050226b438889b508e61cf415f921b135e17ac48689a688e7052400c828102361c44a62428185024dfc15fc9b502920064b2b4281a6fe26d408d8149003226ac03989b32a9e26a486089af0bd63efc4d3411b934e0afc4da8473135e17ac0a48019112a029c4d986a70d0a26ac28289a50236184ca22927911120d9c140883908f511ce00c89ab057e26d428289a5029242cca5890c10b1626c44d38fb513510afe0a4801913564dfc34d8691285e0e04a5d89ad13660d9c1bd899d1342140435389a3042e1a244d282cf134e511444388851e660d4427390df123226c4a5889ae82370cb40a48711003226ac08d89ad112a140434d82af0d2250bc1c094bb134a26cc1b3837b133a2684a8286a713460b3c4d3851b288a09bc443863d0f7642cc8b389ae82370cb40a48711003226ac9bf80a7136a26cc2828685134a11e415f811b0a76065c0cc870b135e17ac23984ad2836269c2c58613192512b69d58619075a43ec4d84473a922063a08dc2bf0bf611e4a37814913661a9c9bf89b50d0a14d425083ad077e0edc4d785eb0236222444288390e8e157442881a906ce188c89591508237046c0a442bf88f2540429c8473094105260a489b685171bb499c86950d662ffc9679203108e10ea0a4c149047a26d20a4c4c900321bcc0a49305051600640a489a9135a10ec15f89b2829313244d0868d003226ac4d384050de6229484589ad112a12b44d2924f0be21184a68953324de20b443d88730916122429787ed1fc204dc7a688fb295213b406d8f87010e1e243c5877d16921f4c0a492af03a60ec2256c4ad00321bcc8458895135a13244d384f3003226ac4d084050dce43044d794cd10f621cc7f084ed028613e44d184cd233626747fe899e89f321ec4d785eb0a8600644d588a503a652844ce81b5133d13ce00c86f3112a13241c292f7072221bcaec44ad8032422c37988950d7a50c41c284c90de612b2264c019099213cca40851689e700644d5908b13520a2c4d290ab014e26ca145c7330c36540423c828b1ff2065c07a84df841a0ea425044c9934e00644d5933913661a14264908b0e6626a488190a9136226941e485fb166a3b9a264d339136626b415f89a90d7a1324a1842bf80320afc4d544c98d461bb424686bd063a1322256d27f072a5762224c143070a43b215fc2bf0b161d3215fc01913561d3485589a5216626bca66858d10f226c44038d81281d0a068a894c1244909362469434823751144d34019849a123c224850f0a260a0434a84f3049a0a042248019057e269200cc44909ea050c126811b136a0a04a7389af0d1617ac2a186b310e20b3400c838509be268c28789ad0dc6186c4d386ef0802141c4ad899d0bfa4e1c335899f0422185c7d0900c857f054c35988710a2617ec36e428189be268c12684490a2626a428789ad023626d430d89a7091e1bbc4d994a3057e269480190870bf612b40a1809d135e)) (q (ReplayFast.packedGroup 6 0x26c12781c691370074413cf071b7519768cd871c8ca70e9c8cf45b98ca616e21f4c5c3110a0dac32e901f1e610bde0d688270f764604796916705ee07ec1f48ba8860f0c1c4414895880a1854a8193c88e2b086c1c486150e2922068fc916290e30e4c433486b8d3e59c237acfbb0e8e1bd2010c4790041219e8fc9082825f121c7b4408b9dbe022c0978eec8c1308bc90e860890bb36fca728ec0909f396c35d48499c6e05d460d48479ae233ac0b98e36908b084ca8194a690533bcc7e985a09033435c1b18167045e02ea40ac53306ca176c2ea8f7d01ea4634165820d0b4216c2405c155025520261408018900f0bfc86883648c5317542e985d10b0a18a47f544f782a6125424f939709ed200622682e30cf915b68a0856c8ffb1a8ca98939d26291a4e34985a92b611fde120960a804700ac011812118051f9e1c2867082ef356468e817718b51f9639e800a8d73553439b467988a2061a315c6b912250d4e281835285ff08a488940b18bf63ddc17f8679033e02c4315809d02cd1f7683490bd25711b061e786c08da31b4400c455597720574613442f9d2a3b345d08efd0aaa37aa027c04f085d1f560279570830f013c0c34129809e04a23e9c04f2c7d1f3602796108f8f013c6d847c5809e41723d5c04f27bd1e8e02791c28f3f013c65e4795809e25223c9c04f2c491e3602793f08ef7013c5214779809e37523bbc04f1bfd005e02780168eeb013c4dc4765809e506a3b0c04f14191d76027947a8eb3013c5334757809e2b723a8c04f11751cf6027873c8e9f013c55c4745809e251a3a1c04f13b11cde0278a7e8e6b013c4a5472b809e284a38ec04f14051c3e0278a608e1b013c522470b809e27b2383c04f14dd1bce027898a8dd7013c51046e9809e2afa36ec04f15c11b6e0278a188daf013c52d46d5809e2a3a291c04f158d13fe0278acc8707013c1c144fb809e28ca1b8c04f13c90cf602789e285cf013c4f5425781ba41aa128c2e1093d04ae0958cf709f60d94208841305ce00ba100c6d5293107ce8e993ae81170fb41f7808a83ab05948e98be2838b048424a84ff27ee148a0dcc853019e125442741199872036475940f3ab0a019a05ac04f038a1b4c2fe80b506fa03cc28e8eb50e7a04640f98f5a8233013c39e861d02320e5c17d8ec48233013c39e83be81e70df40dc85fd05ae03cc3788223223e0d8c7b6819103dd03ce1be8eb5009e03cc05a86d30e7a0df40dc85fd05d20cf40ea839705f608046528b310626341c12893a1238e4cd41b8811884a3341c65292271b360464831935b199507563e18af103aa3cd2100c2d70d460e5c17d8201251e2cc48f491e481e7013c05a86d30e7a0df42fe86c31d6a0cf407986a50b4a2f6c32240f3809e3ad419e86c30da61cf42fe86a305d2192ca359227055e03cc076851d0f862d1c1cb82fb25d6341c8318119194902d61be923f2222186c37681b928221b6c12b80b504a21b5c8348f388db705a40dc85fd2056052c03346d78c361bb42fe8b6903220962369c33f06fa3ad235dc04f15611ade0278aa68d67013c561469b85c24f8a096c2e10259021604280d30eba0292179c2f319051a665848afd02e22bca348c2d72aa119564598bcc8c8318b431c809c8c6f10148a7887b10e654d4aef45cf878632622cbd35b26521502280c04f16022b1a124c04f0491044623c861d19ae0444a6b4447809e2a6a1bfc4010b9d0b760ef8e96847b2f745a8404f847a165c0278f490d3652741bf8a1d088e006402792bf270a0b741b3850126ca288a311d29124964202223c447009e28a22cbd4bb0c4508f6a5d823d0b2d007e2fa801e8c4f0e940174623a6fe013c515460582863362300d5651539165e0278a348aa3057c12e434599ee0d141b244fd8c32017c2d383ae899f2af4a738ab4894f54fc17182e10cf90e6683190d11bcd0e06812888d0e0e2a1a1b4cac128062a421a8c2cf07160d3210ac2270bcd013e348823d0702013c1748399157a1b0c10a8ab7009e006455e8ac50702275c1a882cf06d20e2c27e945727d628021a8d37f009e0d442538a588733013c9bf8ac506a20e044eb8399094f133c28d4399803229643cc88ff28b90dee2a2860d12690d461c0804f13ae00641bd84cf14b20d448838a7d151a2064562872b22090d461bd95cf009e2a641bd88c3075a013c546838113ae0dec2678a59042e0da4167814306a21f348128839111a3cb455b90ad2136129a1bdc019009e2a942a8949d009e0e044eb836706f60b3c10b8399080a2a322a8d37f0032013c557850114fa18149be902d06ce0dec9c284a78e562b12234c4191b161c345e6442b8b1616346cb42f9904e3c220c9d66114a1020e3628f0e809f4dfc04189ad047a52741b38193009e133c0a18ab314a61a9c167838b069a40944469371150d064e7a4949d06ce08f49bf8083135a2a7c9bf8192810708f47a48381010626dc041937f0dd6276c52e8217059e0da434d82f91552123c027814302a6053c1a884a70f9a0eb441c87f51e5a2aec864861f15020b842a895e9153a1b0c560888115210be634d89db06d20b3c37482170d120ba437591690f9a1f2c3e78839103e165c8ad8a9d150212342a894ad15763cb41d694e2842b1a64b384083a6fe00641c0949d06ce020c1678d6107164e144e79197110a) (ReplayFast.packedGroup 6 0xaea187c38302d1045600c854126b65354187841d02290c3e00c854126b6418c18794d50d3211e412485fd07aa147c5fd861b22c219b48da43d589ea143c1ea43f7814e40221ead387072d0f3e2ff853a87831d2c7b141e383c618a47888585200e0f3c31f866f212a0f52131c39f193108ae43d87ed299223ea10ac3670cf1023e342826280cf3f9c25085872bca108403383f907ee2bc42a085390c9a4bb499487dd2af221a404788670706520428f4067894219a430e9135078217dc033822b2cb5019e2478067082a0852210d5e52749094e12991d687eb28144fc89f51f8227ca1eec36506ba056c28a43b3988e40846d643a5a5ca30da1c4c7031fbd0aa60a382a8869f0e2c2c443338a060cca1a2d38f07e907a60fd81e88253061c094406986fa01a219cc4f52b3d06ce11381b2863f125c36040e18bc60382031c07d00c509a61c68268862f1ccc926400180024742178c00118250aa67ab834f0b7a3d62151c4030c2a1c644428fbb09d2197c32d83dc853b4b5c5e14299808a3a32139c70109f508ee09a87b683d30fbc2c041d585be16c2021c0431add071e14d81e8838b20bc8bc41b9822e32620c5c50306d6194a0a4c1550f65027e0a184a680af027c868805729a9027eb138057861a39fa02ad1f91f8d014e3b08fac80a31a9c3578a9880971e7442e40499902149c17940379ef6027c3134023a3aa31d46b18bf103e24ab2006c0370291001e00c86b70daa1b5c330871c800b0e0c0b24003937a0e344ed40018192062c00090d12352444c18c831706ca001400181d5114900162eb8b2f2c5a0e2444e4003831603240008319019e0094066807703ca480418b911321a20d944298047000612f417d8ea88007062c06480010632033c01280cd00ee079490090d1062e444c1b2831f10a606e400691d30a9a13146c3857f038e22c2000c1b900a2062c00691d3019209d414e82a305420c7c0f193bf03be0004011800301964bb414c802f01da13141d280070de24cac168911b0bce0d9c341944f0bd2001429d86f30092012c29492db173a08ec6f44007800e4efc45440038372062c15080c9063e000401184ab000e4efc0f1831700a2015c02a8027012e0d140e28003240e15e4456838b130a051c69c85811aad000e02388b31a8900060c581e303b6032418f82a104ea06e400691d30006000402a804700a6009c04b83d91c7e329c5cc8e6d2546486444c823305d23f42029c0c9000e062c0ef93bf03c60c7c02380cb25da01e403a83d72322048c5998d451b4a466c0838f0302de127c42d40078316078c15080471d52001c1eb83d900f24e92003c18b03c6011c1508ea90af62cbc06482a3037200348e984ab097a1e3c00380270136481ca278338800f3a94028800700a609cc758933b1d7906e60c58311019101460c580c9062239dc8e98ba3001a393418c81b9000600040288055017a32c490c82f11bda4a44119925b014a09d45a490d12352313c3c58d4f1b6a558211dc05100a6015c11c963483731a8c0c580c9008e0c5c18f8edd0372214c0f19293167a3c0a0dccb3d0985062e0c591a9008a062c8688d33214a01146b48e211c3a14a40228d6903164aac5bf8143019202f40dc823b02de006211dc0451622014c46b8735123a21fc4958617080a21120c5c045019208ec0c580e9265204ec699824f038a466c459418b855201146b4823b1c26474c5bf805100a60ecc699816f0ea2062c3c4878b0efa2d246e192b10a0a388a1d9c23b019242f4a6d807509ee4642154c0451ad208ec70991d316fe011c70c83490452225c15486211c2a0ecc699935b1c3a110c29d8e210a52108244bc349008a08ec70990bf076634ca11dc38f008a0a5c6fe91d316fe09d40238e191626032400088972be234cc85e830d00f201d4702903923224a8c3c7823304760e0c7064897808a0324a6d88b31a650e2644b83891e1a230244ccd451cda329ca838de290b71d640228047113a1d4445588af1182226445a82cf0d1a121c357860d10b515e60228047118215e445a48b39202171449548b185f60ce602880531c72399c75b8b951bc23b0c11c86c9067122b6022804714ae15e448743b380a2014c0b783b31f0922a648088a50716254a379c987131a5494379400580a2014c02b8b771ae624f40028d66884310844ac47e79b721bf23e2c4fb0e8606b43a747a18c8a0fdca8a443d887a4eda0bccd5902f234721f9c7e7165d09ee70583f305de3084701827b1c511d9e7628c5b02fa347233bc7c50dad0ae63d082b88b071b0c2c145878c3a04448eb92770ece54020dec5f70c3a06f40e194930b0e19dc049809d02c1070e0cb8199038502be057858689271a8c2fe82c106fa124a453c5e5143d138e92e84e28ed31da4228436d86da271a3b3c20d07f217fa2d6d1550b5a1d9a451d50b05ed094e129927691430e44433437593aa28bc1b786e88517466c1c7815123d2077c38d41c18e5e0a2a02dc60306ea436c86181c100b60ee42ff802f02a24f0a164c2c920a11fde39d87f680d3065c0b49139015e01a224cc5fd0d461a94249d10b02961c6a12cc6ed0d461afca08916104b101a6248849318f6019a009c49900d2004a381c5031f761d1ca65903a8ca3092c381865121fd04a60948a28913f12fc8f69316849f537406541c7804a))) (q (q (ReplayFast.packedGroup 6 0x1394011858b23ce002403b871f274201644908d212322485c40d829d2bb606bc29295ff010a314203bc0190a26186c392863d08de01dc8c893cb024a224c0268bb11b160574020817504fa2d7c6d081f123fd01de31e8468804717f430d93550c8e503c49084830e3e464403b9271198100261d680190046002435d91bb142a0e1c53440238bfa006430d93550c8e248438f91910749002611990f50032186c8f383d10e3e18f423780232796223c20c8555077a2f3462f8008804711bc38f8019064a4644092802307b204040ae879b0ae600c47e4410196be0fcc2c38cf510923a9c0808e6487b30f6464f43f3970a2e3c5c8810117010f666ee90cf1cc50c967f3832487a308cc00c93a100b224846909191242e0a7411d81ae873f48ac1368043055a055400c8513073e05a478b91d300ea464410a84c50e3e09221cfd22b04da0ab40aa83828627097c1c193a884bf019412f816885b70e0c78b42ad8c36400c95c85d3082610441388923094109c60b08bd5276d09b6af380430a2648ac30d83171fce1284136950504e2297c1924271a0064ae42e98411247244c4491426d8086186c18b84a1091e1c7c13690032572174c20895450f4109b60ad804324561c7c2c040438c360c5c24791fb271e010ca7f91348087230c0a7938f23f6123c0219135015253a2021c61b24561ca499c8ff50032127c10a8423118607cc0ae838304e2010c95383448087319c0198cc9046640a42f285d3271e31849bd869b272209b4a0c83d90c8618fc6f88b5718b207ec15682db0a920fb4293842500862d2c82242db806647ec53c8821195a1672156cb571be236bc5bb8da72b2109c61ca90d083e700640f9816884c7174c14d81b282f31b440bc873d01d205e47ad82630c7e189431880e907e6033415692ec84c703a47ad867524f507ae26580cc82f300640bc8ec483cb347429b8d0e83971cf4b1341b3a11a4fba083c3130276048c083819b039606cc9548b471e0506ce18681cb0e4e04ec9778123020e0b8c52f833f12fe1a040d941cb82764bbc189830d14be50c439e833f0db206ca0dccc6d290e05ec29741b38276048c171802b2a1248c40cd962100f2034466e83d10002022c0d9918d05f638e46a08ec319462e5475b90c503f204cc3d541b3a13a0d9417d83830f463a0a004c4252a8e1424004876f1045060e8fc84a119320e7c89b413f86f204fa0c0c579186904fe01b872f0e7604fcaea8264827f088c16480370e7617f49878bef02b23d6ca8482710d26302a096c2c10ff2520c3968304806f06ec010c22306f24de400c818305b61624353943b099a0de411196750286008439e846d0a4204b401b9253070a04fc28287931256249c51486152a5e0cc419788890fea2a140c0837f08c6117c832413f8a42050c00c86a7099a245448889f314ea288ca978331065e22243fa8a7100b744ec0c0915d01c60f7c832403786f2133416d943b0b12060cb3a80210e7a11b4096808f0bfa436c11186f124a60e1409f89f30c2a324c2c5805b14f246c401b8a7a827f0de41119253070a1a9c2fe90db0de214143c9952f110e20dc366858b00b62a848d88aa3006f1b0ca14931b03c200da096c08f02861a9c1119253070a04b44dd882f22b217c453a412d8446494c1c2955d07ea54bc442874729350086a1d84cd00421e7ca6240638d8a123403e811f0942098c89a402180420de4005967502a250ec26682330a42018c23f812d027e016411d8f6b18f904fe11186f10fbe4ec4250412d8bfa2fbc16385fe80c70de4111802124a60e1419696750286006416d82c90bfa15040c28bef02b2065c16382710d4a018c0e591f90d36045c7de81b8804350ecb3a81b302a2050c00c818305b6162435384cd06f2088c37881e5005a4a340968427027e1e7c01083f503d606140ac85ff03024a9c2fc8a70827f59d40d9822306f20b2406680191cfa04fc18695da884f17f40d984cd17de07ae00c80570a36147c213854083cb088c1bc82c9287659d40d980cd02a200640c1808f05b6162435384cd21b600bc30f83f5071a54bc44388371fce47e425086cd231a4ec41cf858b263607942d881cb1f260b1c0f58c248b6300641bc82230de21f8c13887df02b2015c2a0851a83cb3dc40f241b382a2133486d837904461bc416087c31e6a4e24a6194790366187c182418385b61624353943b099a0de416f90d70286088c929838500324cac35b87370e3a100c8d188851f764a0422381830da911b639e84a106f20b049c486f1270e18742fe84cd074211b402d89228b131acca1d82db099a29f45528fc115190b6e2c48522827f17f41bc82231cfa04fc16d4589811e1624a1d8aa92a6614144398fe105be435c0a1903680b71a7c1bc921300b516262668a8083730b7c8c6838506f24cac38884c922f200620c1c3852aa61b142028143070a4cac278865b28ee222444587f50f0a1c748ae80c3078606e40c14587884a2094abe4581842a002a2bfc155072d15ee04b8d5e8a1f14742878579ab9a50fa287c51d1869089605c95d70442089438d44fd8d0a1a2437544c5984e2f0426244f78bfa1dfc27e417d9d7a314c0be8d1689d33a0c67d817d185513165f58cce8987181c32694611d1d12f61cb831928f1110e762817b18b510860159274883b37246444415a09a) (ReplayFast.packedGroup 6 0xb5c29c849b22721284af184910746070c14a40c5a9020312000c1970332092427b823300320214063847f0a66126c35281e700b202a41eb8b471e02000477383e1196e04cc06e8bab02be05648e98fa51ab20e5c22140dd80660374acb8256818f092400c8199010a148479a85392b420e5c75d8eb307d6033408c80c70956060c25f81d708e21ffc82c81b11949031e29c802d018b021428f402d810a032c2868019026e03140f8802d0a66031c91581870492002c79a815b01d9013e0b88396805b00b42478137236a1502016c1f1018a04dc02780cb0032143437780850a4200ac01684110cfa0884915824907aa08cc9c381ef28da1e5c734823b00b218bc12f4221826e15020f8c6ef026e098c2cb92b882cb1b5439b837f0e390316062813702aa0592063c48f018e4c9a062c48f026e15048da802b005a03120efc0a70196013c2868051006e2c1c0ef86132456023c10a927883bf00dc5838a8d019614341104137809e032c00c850d0e7604dc0ef8a8d14e217c40f88a4d044305543b492b90c2a183420889f525f22a2a0f8d29f245628920efc137009e032c286873b00a200643099445110a1d1c0ef81f1041b48ac0c341f1a456023c37f85f11496233451141df8196013c286873b00a251144428747026e00dc583922b042a06de04786fe826f1b5402780cb0a1a1cec02885310032184ca2288890fea04dc39b840108b60f0c3ca81b71e221c720dbc6190c261fd422d83c30f5a1b941c681b7006e1d0c7fe82130e9e0a1c15993d8836f1b5ca8c8c0482e318741608d2d207d04de0db80cb0a1a013c39d805103be05c409b80190186030402080bd288a22147998887106e14d422384d503e105c600c81710186184c223871d096e0f0c7888794836f032c28685350a6208346d981b70e6d083606580190186030402080bd03be013c286873b00a251144428f33110e20dc29a844709aa135c0f8c71d0e8a0064042922b09f6085434494e103e20e1440587d283e313ec30e8019284e1b5c91d90d30e860b0481f8d2d1235077e39d86b2836f36ac212841f16ea36748e990f5056d059624780cb0a664ae4063c4112a8a519a027c0850032031c0db81df15e250ecad083972bba033461c804f245605920f7c01907324f2c14041df818e50ec0db80cb010a14c4265922b0a46059600c8a812b4217c4095ca5d140a4e0451a40c7a45605940aa92b902ca05540db80cb082604aca399467276e031a095c15502560e1406580850a6248f4159838f1522281404289db042617641ff80cb00321434061861722861ebc813845b0786160c3004165836e032c12483830a6214d40ef92b902ca104c9db923c83bf02144ed80850a4602140a182490e762b140c389e10d0a1bfc4398a351ea202148908a5c836f029c0428ac5245608542c580cb0a1a02145488a9d1502148c2f88f1f0d0a21ec41c88411e162b042cf8abb2992155a0c0cd4717ca3f946a54141a6c21932086d3610e7103b61cb8cc28197138c065849f005249d4211808501da032c24f802525da006491588c3030e056c27491f9068a0e5c95382dc81db0944a9f40cb89c60434065849f004a03b49a3801903022d440aa853d0e660e5a076c53f0e66032c24f8025021a00640678b510afe0602065c141093e009406580ed0a75050624f93db028204348c7801916a205540c393af0706095445390288283127c08681410a764f6c0db849a828301f403a81df055e05020efc49f004a01d4065801916a2055400c8227030e077c9d7947905820e0a086c49f0052048c03e8344816b0b5c05a837d06050426a9d8fa680270b0410f9663036a1d4c0098fa90996158408482e3024204320d7c4852171069616f836519ee50043044127a27652ac8b8411580121cf204ac08f04950216450808521161ccc433861b0dda025408a87210a661dcc1298199032e049caac82912c620b2ca98807f07063f9c25083272b26297c0b341278bfa137c3224115a3f2548204ac0850332065c84587330c3647e43918f7d0a66025432640e18032051c14f8774815707bc3d140959fce12842af84210509024e2d385a500bd0216055816102c61ccc30d86ed010a49dc04980f104e2038404a81118fbe1502049d2770c9a5184240847f2b261282042c0ab02c60584004861b0dda021413384a0810b1bb430d88670e660214055809302c2474c0b187210032422c1c186a3022201d49758bd68223475c4a086330a81024e0b08bd50c6a083407882cb1282024c146843d022102ae042800917f61ccc2a080ab2a020ce443387210c361bb408a86a322c218ec1e241158626130ca30830e82030dac09440ab90ce021439086ed0012186c39985410c664584351866f0df2422caf2854108fe04547b34005a3de0012042c7330a7901de160947480cb450480b90b6808701941c140098012199ca4c4023891e1a7caf485f7223600dc09382e506b202ac20985e68013525430d922b0086144c13682ad02aa054c27a80090bf60a241e0945f042a0e0c0b480b7004601dc1ca8435089a0edc250407784620b840d284a90e3e1574414402380321bb49e584c50aba1c7c2e088288013186c18b922b0086006413682ad02aa128437684f506260e7c9c385fd029e054c7b982152bce248c1da822127ce08cc28990f5091e)) (q (ReplayFast.packedGroup 6 0x2475c805510e21e7c397802101da21cc7f08a7102d6548a047c027011e2a040428a76811f023c04fc0271502002453a408f93e6009c0478a8113920de4a09408f8a064fec53840278e6e027c3788019004e03ec047965d139227cc9c18a2306ee48acadb879f14ea158c8639116811f023c04f919b00de050c0aa80fb004e1cdc583879f14ea205c53d408f813e009c04740fb804e027c07d814d14e60904047c17f110a1d1ca11808e82ff03ec04f9015056229ea0a6c14d01f6009c04f80a72846023c439947d02d7050c8cd414d813e1cdc0ef8a7481f727cc0138737139203ec00c809f2706177c51140fb8032009c04f87370286055453a89c913e64e0c8bc8a23110a52047dd8a732abe4a02013c09f004e027c1bc932b013e50ec00c87372cea050c53a879f038a27ca076c17f228a46ac4e0408f8e6e023c39b817f2cde272204fc019149603b404f8a75270a0d9c86386b8813f00b404f40ed813e29f4076801914961cdc07d89f30c2a1a9c4668a2302d654bc4428fbb1e665204539953913920df4a0881bf0d0a24544888711072e027c2908f551c960d3c16982d5080e126c3b587fb022611ac64f40fb94961cdc00c80fb028e0e2c94f8f751446124c4e440fb813e03b60168a74813f292c2e380ed013e03ec19f8692813f027c539873701f6234453b8a790f3e1e0c53a40fb8e6e292c1f48a2281db1cdc52583e9029a06c451d8a31147e465c44488871072210441b80ed09b6063451e85eb0b3a543c86c833521c603ec3de418d8362292c04f8a730d8a1cdc1f48a31232e22143a3869f0d7228c43538737011e02549b7877b059a4f4a076c09f14e606c439b8a4b07d2053451f860d118e2704518919711161d2444388370d4e023c51d8711031a1b2c51e858b0c061a7c909929b0772073422e80ed0bae020c16686b926dd073636287371a5228e440093d283631a8c04f913314e5053604f8a730e2205340d888d10a3506c639b8a4b07d2027c5398a31232e22141a589c10e8e1c441e680630d4a1cf4080915510a228f20a6c711013e29cc39b8a4b07d206c40a68a370d721cdc1f4963d1e5657c451c41b194760536adb873d168d027e52587370d5e1c5c442834b029a027c36989c8813f1cdc52583e9013e28da0a6c73714960fa404f8a370e6e292c3578717110a0d2c53b8887106e29f434285cb0c9e06c204fca770e6e0ca404f8a4b0c26231ca388887106e053453e86850b9606c61968eb506fa48ac4ee414d8e6e0ca404f8a4b0c26231c1f49471110a1d1c4438837138228e4518808f203a162c39b83e90e22085439e87e51e5621440a18a3d2572484412a9472813f1cdc5258613118e0fa40a6832913921cdc52583e90da6040451c809f1e55053651d86d313bd01663d18367265605343d180590a8215740b4405982a208bc94440578e7a016428d8c5b0362015ca828e7e836308dc6fa81d703010536024873d029a1e8c22881b1065a073402c82370302146c6fa8c5b03af4a4415f41cd909e0064a76851b1bf2316c07c90f71b9d06c639e94c72a0a015e00c851b00ae428a0cec75703020dd42a2861102fe067435985230d6e1d0c35384030bea59620cec17f011e24c458395330a0a21ec7e7801f13b505fe5118e710e6d05360a687a302fe060e94294eb01324a220bfc437029b4cac3d140df839a58ccb2940d98c720a6a024c04901b24ca43d1932b00921e8c04280d92a0a4c3c00c8159109e47e400494ed07224de406f8fd10bca59440c095b9029a1e7c5a782f31b9d05364df89cf0e86140c179929104f503661af87a28093058c3d1932b009101366be8e6502e633c2024c7a302a205340bf928d005e47e430d8729010a002428b82df01b21e8c9bc85e50baa05440a6817f251a00bc042800923f2186c3948517092e43443928019109e047c25f83ab02d234840268dcf00924ff42a58648809341fc9488048830327bc38e836f137905fe1c887a281ff03fc36f411984fe09dc13e8aeb109903fe25686e0806b00cc01a8c6f18fe05d45d7404982ba012441d40ed8e7a1912073c051288903761768df281b31b1418f928e818f050ca9140c5a9ee04da033d407026d005610982b5048500060008015004f029c01b4015805a021400a851f000200540338027001606642998019030a1484255932b10524a240a181591fce060c1ae8117097e0c3418c838502fe1e1c44680c7018a312c5cf8edb1c3e32bc73a80d307c204cc14c40c58a420fac062813909ba2034408876d0fc20364ac58bb681b3021429080d908e23f6c0618a04818b30942fc8b8901ce39ba013c6f104c60bfc99491a925da0d841b182972842009c6d184a480cf00547f3815b02be00b42998001010a148428f84ab030612fc033919b102a0c6418680c5018f3bfc7778ba518a23f9477040c5866e031462b8cb51dea355473e8e2501b204cc1f580ff03da1d52062c0c5018e32bc5db8ca91fca2d92063c0ff25a206741f58eda818b06045b7406780ce46a200ac1970332148429c849b03ce03140af815b0152128487a8f011756356465b8ee726ae03fc09983e10ee206749528015049e316a062c5390152065c24d81e700023c0422e81990a423f9c2508cb7103243d4019815914be4d6c7738bab03ca316c06989828003065c0168001018a) (ReplayFast.packedGroup 6 0x408c1ff87a9075a2dac05092c6811f00244e785f312561bb45288a0f0dfe074cadb8a28807f00fc4e5808f149a0d4c00c408f807e272c063825515064304544808f13ea084c342850322a621ec3d4883910e617cc35e86e30bf6186c376803b199a01245128b6b28823cb479780a115160eb415992c70c460e441ff81192111023e00c83530816293201fc503018e1a1412a8405007e27342f993fb22a61c0c4fb8873100a20b44328fe109da050c12c8a4f011e006201fc4050a06031c34281a5218236e43f3926f10f621cc24584891fc213b40a1803f04b200640a389c4807f050c86089d30a8636e446288c9080a17ec30d86ed137a185c0f994a10422163c10e8219007e1e040ab8ccd1fb2030c1b2871f18ad069624684050a06031c34293fb22a621cc7f090c909da050c06386850a06454c43c887b107200641a9825f13e227f401d89ef288227fc1c881a484bf1af4376825914aa097c8c18a1d085636da12fc259091a19bc89c82f9143909662fd861b0b224662063c5fb0c3600245528a8d13ae140c00c835314b200ec518914f0c6e21cc5008fe10b22031c8cc423d8d6e08f4b35803714a1095e2cf959521ea4c6a12ac4ab004f021430d8009004e145c786404986ce01220f9c6e307b505366c68c2d02ea3a12099c44101a104be2e885d70c89049623b9186820f43d48c28477088103de13787770ded02d699c80850012145a013c085001210ec00c8395072202140048385024a041c07b8027016a04bc35b8a2913f24d449c0879f0bd617cc55080b3139d04be08b844709f6165438e411782020cca05ac7590dae294450e8a4f09fa140c1d384870d560e6c04a85b910da199417586ce804f00240428391072a041c07b8125070a02d401386d714a2271452786850a060e9c8a940278d7e1bb47818485001202140838019022e04cc22387430e3a009c22381470cae1a1c8bf814d0e9e201401094b10f2a46f2013c2170e8a1cd400c82e9010a186c00480270f3e17ec12c8367025e1b52013c6ab1e4e20ac431852b0a5a1b3c80e83ed004d04ce1a986850a0627341cd90ab10fa008491a87e6822f1afc3768f03090a0b5c00486b7139e2a4c34286ab0696201443284b3096a1b3c80e83c3022e0cb42c5830125060c9a047c3531192231404789cc820f041c00c412580320494083c6b3154a2964557835313ae041c0e64125803203dc2698a4f1526111c1a98333139a041e05a810081ef00641c28a53153e27ec54a821b0b2a28ac05a87c7025e2a1a068cb970041032600c851701a203dc0648f5b01de03a40838e51174e314c68f817d02b63a6ca2c830b1c4503de07a825481a303dc0f940c98a2e1b1c064819b01a203a477d8cb31cf239447788c53006604cc0fb83eb00821f02064c5170d8e049409d80c91df632cc73c8e511de200cc07283eb2091095607f80a71eb60f9431f83e683e703fc0538f5b07ce18f41f240ff81fe02143fb40ff827e145c12a95a926721bc433983c704ca0d9c1aa81f30d2a0c3497580ff0942058403a8f8e84ab145c99c869500321bc4ad486730e1209549ad850f27960b1458642558a2e4ce425090f527e61a5400c813f0cfe1c241e38f8304de274414588070a1e4f2cad8858b0f9a58345599383145508f649886b683e700640f983550479094655485030a45088e35d8a95145656ec54f413f84460de416480370bfa0b7c86b813f002f0f9400b862a849f43d4250424b842a24c2121d445150908de4668018846314140a382a9296e0e144338a2a81f703ec91d422fa92e2a4a113ca5d0032051ca918a9084431b5c3e982cf29164a5a0f8c1430cb907be158871c83db511436a41e5a16642c42c586e90f2a21820efc50303be539c9178a5d146a276c94885f3042e453c20d836910f5077e2168a5d12a628d44ed8abb03a6453a0ebc72f031a1cec0b580188363140ca668abb0b5206c440987d5228a28d20d8c5012356276a0b5c1d702d6077c03781b083bf22147d786f500420d9ca0b87a283af29741a989db0582051c0e683670faa5054af5938a839b051c28182f509dd06c6afa9548835f140c0d783850362466c0a18fb3103e21f432881c586ce4caa0d8c503110a20bc37a814306ce4eb20d7c2290a0618748c591890042221441785fb0b221bd40a194fa82d7140c0b5822923421124421416babea06bc4e2806f067e05ac1b38eb4835f57d428185fd06fa0b0410f826b2bd606a452a94c926590636397873b15521adc00c81af14a20634b2a41af8e5e2aa439d8a9f003259144428747035e28a4378822906ee0b6411a8843107a3fec28c826e835f1adc346929f14a23cdc85b89cf29a600820c6c60d0716203c94f8fcd139e28a4442837d05825054af587470f3e57820c5d45d003106262059267035e00820bfd0150dd105ae52b8a510dae3c54529414d84360e1c18340fb82de4482076c44721761ada04fc401080613fa010c73700420062047c5030d0a062c269874d237a172c296852b07be009e0fd81888043009c5408021149602140048a7714ea1e7c1a989c9011e27cc78e8f270d7221cca6684c714f1023e0138a81011e10b453e408f804e2a0404280090f3e29d40108a4b14ee1bb41a989c9270e0ffc80d881f10fa0b0419994cd06ce1ae491b8a788043009c0478a81013e)))) (q (q (q (ReplayFast.packedGroup 6 0x11c0044049800e2acc02485c714a501260038385008e2a7c35d8013027e468442780191456215c0a1840b296e0082023c00715660064023838b10ae05545294047800e006435d922b14561a345598013042a509c52982cf008e01bc2538aad0286183435687d106a1011e0038ab30d7601b455740138026011c9158a2a808f001c4fd8ab30032011c54a8269110a3ccc1c686bb002645dc0a48a52808f004c4688007156627ec00c86bb1456011c529838128a5011e0038a2b00262acc4fd80190d7650ec9c189d08027001c004873d0d76006454f8ab313f60e348bc88890a362a1c7628b45080a577c009839680131b1c0044013827e2742004caaf0012011c0038aaf0012004c09f89d10d2a213c07f930f0de2146451582230042486c55581cf035a37646f684a102be0eec64291f9230a04146f18ced19c9011e00980ff107a177a009c01300322a7c529838b028e2a542cc947f1456427c36987c68027001c5594009abaa2aba003c009010a001c00981c1155d004e12a801280770f24307858d1061004e01d8013000e0214a408a2a8077001c0428a94802702140038a9500761a2400380850012011c1678013153e00640a3943d06da01244e840138076011c34482cf06d61af41748007010a186c00486ed153e00644fd814706da274402490f3070a502c11880130041012600380850be217ac01080b31555011e3638007010a023c02382e90d8e0124043848d00761a2400380850c361bb44e8966f13f60e4c4408055150e078c669955d155a15dc5554087800e02140048a9f00760ba4363808701120082047c03714a502260038085008e04fc02490c113a22aac1098de5150d021e0038085150e00ec2828007010a294c0038085027e4fec4e84047800e0214529403b810a001c35d40278d3e095a00ac0370dad001e0428009007600843cf80150d6e1b54003813f0e8600642fa84a1075a23ec3f58fe10fde374c8a081430e3a0b7c8cc40078076008400a86d508c2002435b809f004e1234042879f0c361bb436b800701c240dc40e881f0fda1fd404488fb075a011c30786e910de0e540f193be808f1fd422c80bd008e085c0438742808f002435b86e70b9a4f543a780470dd102262db85f508b21d0c05e808785823ce2003c0150dae1b5401d802108c20024003871d00121adc2fa85ed0e861d3c26384fb059e049c00c40478d3e565200ac03b004217c404280090f3e0054542808f154a08ac89f4015807600842f88027091a1af404780b50f5202240238a8d123a2a24342913f10f221cc7f08087027e446c4e58049144a42e46e986630916050c8cd82f713ea028c00a4087807600840478047151a44fc4398fe1018d011e01d8021016a1fb444887f52abe17c4013848d011e0214004879f04aa118447d8f4d075a034c342913f071249bc43c8873091612243dd8fe12296374c13980470032456c2b64047810e036c230813f009200640b68e1708ae183c0238bdf0fd22d243b68741014a4b740d540d38076008404280090f3e02d43f685f11e9a0224aaf8027091a1af40478943156e150c34580d314b204fc88d89d7003228c402495df0146453c6798a0110f2050c0a29199059a0bda069c03b011e02d40448ab70d16150c010808500121e7c3f685f11e9a0284a508a010032051c1a98cf313ae0d9c3e140b580760084047808500121e7c40e887b227e2a349f4903a8113009c34f824d0bee154c01d955f004217c4371848d0d7a023c04280090f3e1fb43fa80b5151a118447d8f4d075a56542b784cf03461514307845501121164ada80d30fb61d7c052823321d24a2c88d8a58816b009c34f824d007600842f8848d010a00243cf913f10e63f8407b8461249e0e2426c80b481ef00ec010913f10e63f84013803b00425574063c01922b6293205ac69f0bee154c2f88529267a52cc85c8dd3075a12248a590c30ade0ec45f387db04664f7201dc03b011f575405a403b84aa002401d80b3006e023c0638a9315062a5c5278503080a53344398fe120360062063c03b006e023c06394810d7a02e405985fb082e021430d80090dda006466680f7022e0d9c11e810102d2533452689f1261e21ec202861701864d7c3fa845b2a12173a08bc5eb0a8641cc428887b10e61fd47f08f51022e294452689f11202140c924913b22ba490c0619523043a0864233839d09162d6c3ad92f2822f073408b838713f1045e2758a2922ee27e207bcab71542045c52a40c7a90202e405985fb010a1bb40da82c10ff2087c9c38305081e51e415292ed01ed023e01d803701661b543a7808f072a06d2047c6d70e8a1cd400486b70e3a119400c403b882e095401d86d5088e43043a7808f0e3a520400486b7080a1b9c3a185ef0a86084c30b8f210fe2213441986b309f63cb4a208d7b22ba0062047c6d508161acc860874f0d0e1b5c04794810091023e00c80090d6e051c3a1821721821d3c2f7848d080a1cd404787a7018e1f2c3e7881f09e2198c245948109f61f1445140c780121adc0a39121247e13ea047c1471fc23d44278803f8cc645a201dc2550012031c342803f152624ac4e7848d218217cc550803b14a2283c37f81d3247e28a201dc0090d0a2a1401d840b13f100ee00490c11542273c2f982130c2e023c01d8a29047a06dcab98fc310f6) (ReplayFast.packedGroup 6 0x3cc0a58641000101a6034837d0172049424c40f58e3245d450440cf85863372041c5f10012462c6c28a51141e2a94369966a80974ec41fe401786860d0434a85fb08fa51bc00b82010382012c041805f07760ff45c68b34810717eca37912d095e148405b85e1229a020c07a80cf04dd005e2fd80170c8a02dc8fa41938326068a0e5c3af0491070634a871a800f001c12841b5800e089a0d8c007036105ae003816a833b001c0ce4171800e05c2095c007025506ce00383f4835b001c25e41ab800e19da0d2c0070fe5000e00380028347001c554419b800e14020bcc0070c0105de00382fa82af001c2644153800e0fea0a7c0071a59052600387d4828b001c66c413b800e4e7a099c00710b104b600386b0824f001c8734119800e568208bc0070ec9045600387568217001c28e4105800e1cf207ec007158103ee003895281ef001c4a740ef800e2b5a074c007072d03860038ade81b7001c56240d3800e147a067c0070a31031e0038a5c817b001c54e40b5800e148a055c0071469029600389da8147001c536409f800e2b5204ec007159d02060038a1680ef001c524406f800e2aea02bc30b28f1013e00485150046013c1018477041256a2027d2cb0011012e0f0841a8047001c02b806f0a3a2344003805700de147437780190e7a01dc025804f006e02742e985e50bb2104c208826301022f5c2608121063200bc0118547034d0276003805700964cc204dc007030227d438e8a050f62280204cc0071396289436a938315210206027804b05be0d92027c007009601dc02b86ef0e7a0024124804f04c64e1c1cb82fb214a0f2a027c00700322f5c02782808097001c03b806f00ae1bbc00c873d001205540a984f504924e1c1cb82fb019e012a03bc00700ae01dc0aa815b030e1f9203bc00700ae01bc28e84950e7a3364101807702be4cc4099841128ce0fe4a5e4077800e1f94040818680df01bc02b88c3000e05540ad820d0fc901be00380570dde006439e806f2146535403b8155091e0e5c0b8831d0d46092203bc8c300ad01be00380570e7a01bcabc81b3257205540a7857a80df006466a8fed029e42fc0d9857a80af001c02b873d0a3614540044057800e146c00c873d0132015c3b3965102765424782819b27de4a1c3cf4057800e1cf428d8099168e006404e85fb0136176402b806f02ee102c03b406faca254243254057800e026c00c873d072e00dc03794ed00ae4fbc3f2965106aa05da04dc00700321cf404d8397006e01bca7680570fca0d540bb92872b11026e00385fb0e7a2d1c00c94f10b8201dcb2881768133001c39e851b168e46a4b10932925da026430e8179013602742fd85e6813b001c39e851b168e00841018ef7013e02748d495790366170204ec0070e7a027400380190e7a4bbc0ac813b02ed027e00382030042146c39e85f70bfa027c97780ef0bba01f49b5409f800e1cf477b8021013b2eac2128f0480ef001c30e80190e7a17ec0048bfb19fe027437c802f021601dc0ad94d5054a37e203bc0070fca505c055406f86ee508c0dd8235077e5044a76819b27de4a1a036c00702d60022009c00700260dbc11982e9001201b40108507229e21cc78d8f5100ee0e0c3f2806f011e21d407d8a5c811f001c5484077802601b401080090a0e453c43e874910e63c6c43d87f500ee405488e808785622a2a03bc0070452004c03680210012141c8a7887b0fda0dbc2f980770e7a509c1c782df0a360f7203bc007001200842838a9110ea23ec0c283ad0ace20fc003851b16a603fa036c00700260dbc11982e91e6e21cc78d840b07061f94036806fa53e40540378a5680db001c009836f05d208cc20583830fca1a340048a5d03be0b3c1b686051551004e3468009002601b403b840b0041021617693948027001c10f82e9001218742fe80872906004c04284cd29ee146c04f80a3011e536c266878c813f001c10f94f705d213342818aa9253e2942047c007043e53dc28d9483099a0b047d480130bfa1874051808f2b3242f467f906e811f17f4047809e814703a45a081c6813f001c57d81cb054a1cb2047d1d326b656b2043c2c1043e0ba4043903f010a3f8c7d480b32c6d0226664815b1a3d021e003800923a60a8404486ef0a361d8c9ad80872c4205e2044c0070c3a5994b31812d0e79021e00386ef0a3658b2042c02100121a34042821f05820ba4283808728861fe40d483850112004c04785fd0c3a0584074820320d2071c79a844f1681023e00385f10d1a002428383670e0a21cc7a88fe110f620e42fe82c10c3a087c0a1815b217a4d6c6e990d32382132c39e858b0e5a4e54137866b14c5022600385fd0c3a087c15083192c6e02240ad8cc90cd6146a044c0070582187412e8d1f0406146c79a872d0229021e00382c10c3a087c8e99439207e05c418d830b010e05742a84087800e17f4160861d043e09ac18293990e7a1cb407e9092810b04fc03bc00713960a0c4ed406d800e271494f89da80ab030c30b85c327020dac3e487f10b76149c22c4049800e2812023c0072b91004e30e80768013001c0098ab3008e2a7c0248009155e00643538055152a121c5438613080a291c1a7814310a901560038009008e2a7c55986bb00922abc8cb8faf004222143a38013091a4324555885106ce505ca40884e8013)) (q (ReplayFast.packedGroup 6 0x24011810502fe004c0108695002e56c2009c0070012429c7d787130c2a462c80a8055002606bc4ff40138046041420b93f30026019657c84a080ab009c0bb8023020a06340368018808f17cc4e640278046579c08240138d6a009a003c0090026001c0118105008e575406480fe808f002400980070346006405a8023020a05ac06381b100923c9c4394013802648ac0554013811e002400c80b50d1a004c0248065004205140238143018e046402a9646813b05dc0748ec080ef464ca9388730346294438a89f8809f027403b863713a5008e011810b009d008eaea80228187073c374409f816a1c4caf6861503de1ba200dc0b50e76004427d86b7022a006c09f874300d212ac04f86e901861d3c2a185ef05621c74109803e81871a7c8fb886a813f02d439d86b32bda222444288391f7651043a792350042100c00f81f1250101a636a8447016a1acc3538405288a2224034871d1ffa55743a74069816a1acc3539445111220e422384fb2aba0ac43a794410dd1006e05a873b0d661a9c27d86d7059e006c22386c5091a00649c2814706ce1e8c6b685fd0e3a1874160821f22de1a74a1c91d3029e054c0e8955b0dd1006e36b82cf0e7602d435986a70d1212ac24381d90dd21b0c00d8d09004e1d3a00dc0b50e761acc353888703d9004639d8115002202d4a40806901c21d0c00d94230dae027c10b874f0a8617bc01fc6d50c26101479180e6803702d438e801b00730e3400c401b81e602d4a4084470e3a18547d888851f760ba4290803906920dcc3eb87d9018602d400d92810806142a01cc0f306ce520422384870072058c0a1803e81e702d4a4084470e3a18547d888851f7622243d480e10e8603cc10980e106ee5304a9b80f70a6a060caac81c31ef2331a07bc3772a6e06a40b181690286028494085bb048903ce05a9481088e18547d888851e661b5c84f80188073038435184a31fce03a4181803903863de2070c73b01c1030e0a185de813f52042fb81bd0ad2027ca98406980221ada01fc0b50daa1014aab403b84ba14d468f401181e600ec39d948100a20b5c008830301865044351803f004214147d78717070a01a40e186a10cd23de4975832a80d300640b18169232247bc5e6403f8022504416b955109365204069853b292217fa01dc03b0e76036c34282d70186006400880c7028e01a4aa8803f033602846798169004204942ff403b8186004409f873b01b61a1416b948129820c0c05e832d2152008408d8191011e01bc7bc803b285203f2070c03700d1030e39d8aa50346004434286a701864cac07089cf141e59bc4398f1b0485038624980c383460064b2f86a705ae030c0a593cf13f22a84a3191a28187004400c80e105ae4e6c11a89cf0346597c35389f9150a52048d188890032030c10986150be6034c5778c491e4a4fb41ff844b004210fc87a8c3e81c3273c2f981a32cbe1a9c3428a0f21f218544fc403f8e76036c052819b0d0a031cb37887b0f5217cc10b836d048a0b340d48302802306940089481017900461be81a5014a0d9c1bb80e10e76036c342966f10e63f8406382171ea20ba42908019007e051ca8e91690042153c07b80fb07fe101420482d505a611e4008873f2b82200c3b5815d08d6044c63441a581c20df41b3873b034a275c4e586131f824c7c010811b1b7106961bb8367034a1a14b3788731e36371452683670b3603820d2c0e106ee0d9c39d859b14b103be924808e81c30df44e781a306ce1cec55286a70d0a59bc4398f1b0486068a04fc32d05ae06940bf863f0c7a162c0e9802106060d9c1be8377013e4f6407080ef03c6075c17383711f6a0cf20f1c70b153210e44f340ef82fe03bc54c86b303bf10e455240ef8c7e18f49ec858b03ae111c37486b71f6a17d4af6888906f6085c38740e1816a036c3428f1f10f220dc3fe86ab0d5203ba04fc1df016a038404f86851e3e1aac8df41df8e9e075c54c843915b1075e3428bf91e3d074e0bf8191841e18f43128631023652442ff92df055e02dc0b09185088a1784a9581910a9906962c5817f034a54c419686b3016a1a1c64986130da906962c582d706060d9ca6491ba833f184c3068aca82ff1cec004817f034602d428185a90b1601bca648ac882ff1b642d185a90b1606940eb81d3033e1d3c0bf888910720b5c17484a11eee0c041d6875d035217bc2ad419f8b5218f42c581df0e76002428184a1033e0eb40108ac929de462a0efc73b00121b642d4858b1eee3e5c1b3963d1511075e35b8aa105ae3e5a0e9c1a50db253020d2c5a30b52162c0ef873b03a604fc0eb874f09f61ba40bf86d70d1e1ab44448887059e246442081d9090a218422383c30349075e09f873b0012140c0eb81e3202a22143a386f5222a040452a41e3956a28bc52b963913fd074e00481d31b72140ca1586fd10e63c6c80a8ab5145e36dc4ea41df831a1adc5508a29154650ac4fc85eb0c1a52d452886f1027e0b7c4988ffb045d074e3a7874309f647340bf403b8d0e1aac01d41cf83ba4ffc8aa925723bd0736387870d28ba0cf2057c69f242602bc0b4403f828e00fc6fb41c18032474c0ae84c4829703cc0a58021004602c605c837d0d4644ac1128125031e56a40588876829703cc91584170f3d03ce09f806980d20df489785fd0d46128c334871b18c6) (ReplayFast.packedGroup 6 0xec002847f031e120423c82e904ba2f340598f1706aa0b6a01dc007009a00ec02b853300d5015e003803b009a0074664403b800e0134009864d0076001c009864d009a015c5e6853502f9015e0038005009a004c84e80570c9a029c074803700d214d4049865480d3001c0098005009a427402b80e902aa0d5417480a7006e46e41c28cc902b245340ce8e9a80af015c81e404d800e001417480a7255242f40038013009a19341748005014e4aa406684cb23360e0c3d180970a210136852935b009a466c00982e915e2092202ac0070bfe058a002c06900260ba400280890c9a42949ad8af100a902260348089248e55e4338408980d203ac00981eb2a2255e4190400580d2013400280890c7218b483d8321198a19c41498f3a809b001c298853726b65662002c04d00d2004c8e9914d000a46a40b04005800e01a400982e90996466c1c187a3000a025e0c293f8809b01a4009809725da474c86884cb00460ba418795a7071e4a4402688471af2359411d85bf02e608e46714089aafe217c1904069811201a41748bcd0166027c058c3830f464e9a04fcbcd071e1954aed8093800e0ba439d809303010226003806905d202c404f85350076032c044817d05e602cc94893692c62421467f40b3827e0b0407440b1800e065c03485330936022410282f2813f01a404f82f302b637ea04fc007002604bca338199032e0ba404385fd027e2bc427b81272779021e00381970332081402f810d208101a6003801300d2021c29985350c99021e04483e280d34eec6488087002601a463080070046004c053809305761ed43dc87bf0f2206546de93631b65024e00395db04ba050c5e6838505d209d407480370caa055411e801b06de20bc8ba80a4810f212c6be406983f207dc73d405b814e001a023c02d000d004e003858b002601dc3638047016a02f427181a300b600842828069006e02946db955d00dd01a6003801300ee1a2402380bd09c6068c05a805b004254cc4398fe10a0a06d202dc007002601dc3638047016a162c174847900b6029409f9101017205242ec8441075a46ec037859f2b5a4b6431f825280b7011c00980bd016a162c79b887b10724604860806e808f001c009807705d2016c2238a830c2601a4549802d042a5034023931e80d3001c22386891b8a3f044448885004220e43a392351e6e2a5c4e685eb10a20d9c23d405b800e004c03b86e50d8e0ba4271805b0d6e021c01b80690e85021e003801300ee1b1c17486890b16016c36a861309c61adc64986a7288a221479988891072006c36b8249059e00643e99385110645c41b382ed0b7a1c74a0b85590c3a3cd416080630e9e11fc2d6405b800e138c00980770d4e016c5428613010e08dc5284087800e184c17484e30d8e08f43538689006e273c2f9927880b7004c03b86c70b16016c043803713963cdc43d883923025574544408785d22934080859a80b71a9c34486c70c2637147e08889110e22140108c9310721fd43a38331065e016c0438851218200649c28a54810f0ba41b587a305da02cc9ca8a5480b7008c79b8fc100421b9401b840b118a23244de80192182016c82187e713a6139c1758d0880ef001c03b86e5010e2a643598a8d09c61a343098aa5080a3f040108093006e275c2f9836f1e6e49e443d86591f96102c50040938d6629643cc83e8810f001c1208073088e2a0c010802d1f822a4a03bc007017a090406d4013800e12ac03b802d01a6006401080130b160ba40438197033215f404991fd0f9a04b4773868d0be242a40bc823d033e49e2043c007095601dc01680d3002614f4003408383661c7203bc01309560ba403b824900da001c23c85fb280a11440af854080db001c23c806c80ef001c23c80130956448c036c0d30a71004e00980070e760ba4010802d00361a342f880770d5e42a40368a51020235dc5424077800e00b400d80210e76036c85581a280db00dc2f884ab215224c40db88731e36039c5424013800e18941748019002602d400d86af281a08547b184d10fa61c5c4428f3304420732009c007003218f4255858b0026023c03680d3034612e407e85a70b4a0f3a036c007281a545c1d6806c8027001c00c929f0d5e1cec255858b0026222444388851072210441b87471e6e01dc2b88fb52c2e11d44e54077800e18fc31e86250e76162c1748077099a13cc05c8a570882041ca9591e680ef3cdc34689d713aa1b349ec89d3208636e493140138032039c8be901500262932036c0a506de46ec91a806e80ab466c12440278a0a068a00fc0a5034603f400f804880471484003401785de3282009c08713e900260c386b6800f008c08295d5000e008c08280130012006400b84470dae16649c284fb06ce431a00bc02700261ada004c013004e001c01181050012111c35780170e3a027c35b8695110a3eec0c44017800e004c22386af004e04fc3a186b700460414004861504261c4c444888510823eec076802103ca1d3c2a185ef24921b52009c023020a009c0bf80070026005c09f8a93031a27e44e786af0c2a1c4c44287471e6e1a5c51440178012015401085070026009c0038023020a2a4c0c68017010601da02ac013004e008c0828055141e02c40808a5080ab008c082921b0026009c003818d13f2294446a8aa0802f06340c94013804e))) (q (q (ReplayFast.packedGroup 6 0x193484e80a71fe600748a680670042007c929836506ce050c003801b0d1a004c00283112852010c6798032803f001c00b800f05d2001409e80a7068e081c009909d003a512c18683111fe60e0c3d18028803b001c0118017001e0ba4002813d014e0d1c10392a7061a0c44009909d1fe60c2427c92ab023209e471b8ebf1d5e38446ef83ed01ca4c2c3d2880308e256ac44f8ebc802f007c0078005002e0074015901926b6466a015c00700260ba41c1817115e24d6c8e9853702c1007600b8005265600740b891d30f85007600380172656007c240847905d23c5c29b8248802f0074015811901d2005c025402b800e007c2408479027e3c5c29b8060803b001c00f90a5001e0ba4015801d06aa00f429985312c5d00f600390a51135007600f801d000e4294299802f8a62217200ec007214a0074718402b8046001c1c1811901d208cc71b8e65047636542998ebc803f003c009909d003e00f4020802f0052202c0154041801e007c01e8013213a0d9c9298119002f005c732403d8046004c84e82e904ea132c7f99649252210741798cab01ca0e0c0268c79082a3592017c0070026003c326801b003e1cec84e82e9005200ac01b82df09f20d948a6814302b6008401792911af252dc019d65f034500be007801f0286004ca14873100ea4f4486e8279026500ae011801f0026003c1748383023208cc9aa8e371cca3afc7578d79194208ec30c83ed03fa098409890331c222e4c0878d3e8053494c025401f800e0014009800f213a193401581ad003e0c6413d873b006e51e4174809a803f001c009800f0c9a1cec84e8005003e00ac0d680370de20c64a3c9429062a0e1491e836706aa00a40b08827014200bc010843f2446001c1d681a90e760014174801b01a60254996811f024221cc7c08f1b0aca03d40d1804f010100be003873b05d2105c09b801b0d1a02542f8887b0fda00bc2f88403299210c2014c00706ce004c007864d0e764274002801f005606b401b83191a4a50a41c282e90a6a057c065914d0036008434680950be221ec3f680290c1600cc4488439004639e47288ef11df657e41788f8b2c3100ce003801b0e76068c56d90f88053001c009800f229a193429a800505d2037c01480a924e900ae003831900660664046802b2b4e0332019c03323a605a2019c02b06aa2f72015c01305d200ca00fc013001e427400282e905e632ac00f802b035a00ce1c1813b26a900ae0118d6505e6003c20e80050632004cad3835502c24aac65d8057008205b469b8c6b006610ca00fc0070026193429a815f229a2d8c010400f800e0014174803b001e06640228059070601341658205233a00ac29b801e8057001c0078199000a00ec02282e900b20e0c02682cb040a4674066853502b606e200fc007000a003c02282e900b20e0c1c28199009a507c1658205034e077403f815f00b60d9c31c853500ce033400d809510f621cc78d8157003e00ac1e98098803f001c0ab806724ea00f42558077004254bc00f4059800e0014007803b008a0ba402c82f3010e14d41f14059800e11fc8298643040a39f406e800a80af301c5d9404daad64caa025c11901d23a02022c13f058202cc08c809d000e14d475e4043800e006c34685f1216a21cc7f09037005f068c56d9158801f001c009800500b600ec174804d001e00bc8cd80431afa36f46d98d2b17ee07ec09c86c902f601046ca8319285220d402580c1017e282a021c007000a004c02d82e9009a003c01780370de200ec0218c2118aa2f846268f7f03f61b240b78c33063250a46088835008a012c6c980e3188e015623c863b0c5e0af2025c02307de412a021c00700460014009804102ea05b406a8d371aa634fc6a681fb02721b241f78319285220d4825402f805e0b0405981191a7e36540b68c32805f0e0c3d18c291a7605b46c4400f800e00bc026800500760ba4007804b0a8218e4316805500f6015c3778137081a010c88081a105e5015e003800500760134017800f0096150431c862d00aa4f4406940558046001c00281030026048c98b84ab09c630f42c186f9163a2bb459d8b0516860354364883509c1012e003801305d211fc321862f0396001c317847900760ba49e880d30dde13d4189402f800e14ec321853c801f001c0a8815505be004c002805b006e1bc4081803b05d2034c25586c5023e003c23c848108fe190c31d862f09363a3c0ff82050646069c1aa835b005e179c1d0856b00b210bc72e81e91d39003e003800502aa013400980d3097e1b1498d84bb05a2047c0a8803b0a8218e40258057001e0154116899080af001c026815502a20014069811f097e150431c804b00760d54b0289e905e501560118013000a0554026805b006e034c25f808b187a1b1416f803b05d20ecc27c8593169a2d7c6b281f518ee4192025c013071e102c067804b2841013685f8ff705820ba48cd8383278100ee00382e9014e4ff2002c00705d2001401d804d00aa150402b800680ab001c02a803b000a0ba439d90092552065c5e6830b01664ecc84280b080ab013401d801301d607ac01d8005009a0ba402a83830f46001cabc8e8119f205cc6c48057832e0fda02ac00701d64ecc14795790de2075406c8540809b001c002803b04160ba423f863b009a42949ad847305820e0c02a404d800e) (ReplayFast.packedGroup 6 0x1c002800105d20854006801b014e08f4282802108f20dbc37d868d06ce004c3d191c5014a06044eb86a7246a00644e9800322fa222441c800f06ea50a40f08453002a18649304015800e00041b3800505d20854006801b014e08f42828021002650a40f0845303ba17ec316858302123dea007c00700020ba410a800d0036163404291b0801b001c00082e9042a00140538013002a08f4282802108f200c4007864d001a1e8a00ac00700020ba410a8367014e004c05a801d002a1e8c99580190e861acc35b818104261a9c8be88890f5a1fd400f864d0566450c36a401f88ba44ec36a4015800e000417482150012029c00a401d8002004c174801f003a1e8a00fc0b500020d9c99580390e39007657881aa8013001c000836b003602d41678349014e004c17480090ef21acc57880310d4e020c2e28d6c8003001c0008013003e11e4880923d058e02e400e8125079d007e003801d01960014010801f004e02d200fc007004200740658005014e000401b801305d200a416780230d1a14142f894b5036e21cc00f858515b6171c9b7401f800e029c00f8a110d4e4952011c0070026000400e80cb00362bc4aee8023005e186427b8583023a093a014c007003a032c0538001006e00a400d80230e0d00a60038005014e000401b8021003a032c2828a50803b001c00280a7000200dc009801d0a62132c014802b004204dc00d801f0a0a17c40d1944d07d227c2015c0070002004c00e85310996448c880801b07fe00ac01a8049011e086c30b92351f8601ba01ac007000200ac0538037018d00ae0038013003a14c40009123003600a426580a7006e00ac4f8944d0bd600ce00990b314a900ae003801d000214c4891801b0026132c053803702ee0fa2014c0070002004c00e85310996029c01b80db00520b3c2d74029800e029c52c401d800e029c000803700260ba457895dd006200a40cb853309ee1934804801d005e036a014c001006200a401540318172003a015c007016a00140108505005a068a014c00100262bc4002802b001e00a4003800100265774578802f0c3213dc2c18063049d00ae00085fd00262bc405c802b005e1864323858304b6004c0578064805f001c0108005014e000401b802f0a0a00cc0188a008067001c0168a648063001c05394bf0d5a2af2017c007014e000401b87070db6473c36e402b800202e40098af1000a00a60118007004214142f8944d263e00b45034023800e1a9c000801315e2029c01b81ab00a6221c4428f330dae001c00280a7000200dc0d586a70dca0b3ca5f85c90aea0d34273802d0e55007e0d58505032500760bb80e900b9003e003801308f247d493b400185d2003c0008248801b0b7c3788013001a168400e815f07e1007600e80068003001c00f86f1001e002c000815f003b1504006c055000d0006007800b001a007c00e80072b820004038401d800e570400380010de204440038001258a0d5c404400d800e008c174801f014e00749dc90090de2003c00985d30bca1764a33824724ee4cd4240847f01f2126c00c8021283e4d0c0f381dd25c241f40058001066e00346cf842925ae04d401483551ab63b24832402985be1cc41b2401f8026003ca3995a3000e003c009864d08f2008400280290a0a007a014c007003a117423c801902ca02d200ec00f05d209241c78229233601340a880070026187493b802d2022076c00e935b10be193200ec0070032428c83180d30a82047c24d400f800e0014053801305d2003c065802d003214d429884170bf651bca0491d3003a1874062840b093a270c08b828d1d220e0c0e09369006a303c0a68c73007631c46408031104205d460f401d800e003c01680132166001c007802d2a2e0eb427180a7003a02d43b080510e26222441c87431e5a1d3a00ec007001e138c053868d1b72410c43d887310721ea478d801d014a039c4e5401d800e1a3401684e3014e00bc7b1860b003a014493c400f800e001405382e900361a340078383003e1414010840b246a410c43d88390f520064014802b003b004c01982b3003a4eac1d68f2d00dd00ce0038479047e01ba017c00708f2004c108920b1e82427200fc007139e3cdc4398f1b0346029c55286a70485003e003801b003e4cac00c802f139e3cdc4398f1b001d00be0038019012200140538505004200a42f98f3710f600ac024821301dd00ae0038f3710e63c6c0539383140237144fa4029814a275c4de92351b72513200fc029003e16cc052401f800e006c00f802b0be60ba40bb812a8057001c79b887b0f5220e40028505004211e405380130c3a045c159823f003200ac91a80a280571a34167814706d9007e79b88731e36004c0158275003e40542da402b80323cdc4398f51213e4e0c4f84029800e006c4e781a314a2007e79b88731ea2062a002c005003100760038073022d005e84d8a84801f068c542965f1fb50016003800f000a004c00b830d0622007423c8481003e17542f185db22be071c09b82a704f2020a00fc007000a005c00e8311061a11e400782e91fe6429413c801f00520854041401f800e001400b830d001e0c4400e8ff3214a09e409e849b040e079c174801f02320e0c71b8e111bbe30cc119930b01ae0ae200fc007214a07540178e30803b001c0078017000a0c24188830d0026)) (q (ReplayFast.packedGroup 4 0xc000836728220b5c004864d0b560bf40e48f5d0a8100360038009000a0aac87880ba800b000c0028007000600041b3941108f20024a04840d2a2e503434880b70962017c1d481408013001c004800280170abc75a4001800e000c0008009a4560042000c0010016000c0028007281205748014005800e0044a40806c8003002400280210002011c00681a31e3e21cc78d8016801b00040048685000a43340104009800a0084000804700b6077a002c003290200840008047017a2a4c7e08a828003000ca408001000e008402386b7016a000c008811500b6002c1bb837d0eba1b5c00285f5042e00fa002c5430a8a030c3a74003800e00040048003027e04a450e80ab003200b40024009800e0004001813f02522874055801908f2448c002d3851451000e0038001015613ec4df85f3000600140398a31036e1a9c4398f1b288a2892002c001000e008400184fb015600b451485051e7a2892001c001137e13ec1b381290496000c0108005265627ba002c00109f6141400c80ab071a0a8a001c001003202ac27d824b137e48d45168543000627bc44a8098800700040e2812880030ba40008367000a1e8c9958002800b001c002800105d20854006801b014e08f428280210df61a340048367006e052452c8033149a11ec4768dc48007) (q (ReplayFast.packedGroup 3 0x2c002800106ce000c004847f00190026001800106ce0014005800f001200360038b730bfe4ea2004c079001201f4007800b26c21ce403f82cb000648ac007800b001a00041b3816705ae508c1818cff0cf5003e0008367001a1f0c001814b0376002404e400b800e00041b38003001e11fc240800a801f000c16b800700121934001800106ce0bf42a0819703320ea4002800901a20036003800900020d9c0019411001a06ec0a581bf09363cd404e400d800e000c000836728220b5c0028009001a4edc078833b004a4d3424d93610e724722006c00700060034056800106ce003c23f800a801f001c00680ad004a) (ReplayFast.packedGroup 0 0x7001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29699 : (runProg 6 (evenMask 217) (s29699,get4 s29699 0) p29699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h79 h91 h96 h103 h106 h108 h110 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29699 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R (R Z5244 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),Z6947,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),(R Z7577 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3880,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1141,(R (R Z5597 u32 32) u96 96),Z1141,Z1141⟩,⟨(R u120 Z2076 120),(R Z7089 u74 74),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2945 121),(R Z7737 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4371 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1338 u74 74),(R Z6284 u47 47),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2350,(R Z7261 u110 110),Z2350,Z2350⟩,⟨(R Z3181 u64 64),(R (R (R Z7847 u47 47) u64 64) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z729 u47 47),Z4632,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u78 Z1546 78),Z6820,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2659,(R Z7443 u64 64),Z2659,Z2659⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),Z5338,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,(R Z6988 u110 110),Z1937,Z1937⟩,⟨(R u117 Z2845 117),(R (R Z7624 u47 47) u108 108),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z228,(R (R (R Z4069 u32 32) u79 79) u96 96),Z228,Z228⟩,⟨Z1172,(R (R Z5626 u32 32) u96 96),Z1172,Z1172⟩,⟨(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R (R Z7141 u74 74) u110 110),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110)⟩,⟨(R u121 Z2981 121),(R (R Z7767 u47 47) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4433 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1388 91),Z6537,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2454,Z7295,Z2454,Z2454⟩,Z3256⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z6874 u108 108) u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,Z7468,Z2694,Z2694⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3789,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,Z5360,Z1098,Z1098⟩,⟨(R Z1972 u110 110),Z7020,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2904 120),(R Z7672 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z290,(R Z4119 u79 79),Z290,Z290⟩,⟨(R u120 Z1212 120),(R (R Z5646 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2234,Z7180,Z2234,Z2234⟩,⟨(R u121 Z3039 121),(R (R Z7793 u64 64) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R (R Z4457 u32 32) u96 96),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),(R (R Z6692 u47 47) u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7367 u47 47),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3319⟩,⟨⟨Z903,Z5076,Z903,Z903⟩,⟨Z1761,Z6907,Z1761,Z1761⟩,⟨(R u53 Z2727 53),(R Z7486 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3854,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1119,(R Z5540 u103 103),Z1119,Z1119⟩,⟨Z2032,(R Z7042 u74 74),Z2032,Z2032⟩,⟨(R u57 Z2927 57),(R Z7696 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4228,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5866,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2267,(R Z7201 u64 64),Z2267,Z2267⟩,⟨(R Z3102 u108 108),(R (R Z7826 u64 64) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4524 u103 103),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1497,(R (R Z6744 u74 74) u110 110),Z1497,Z1497⟩,⟨Z2601,Z7401,Z2601,Z2601⟩,Z3376⟩,⟨⟨(R u91 Z958 91),Z5137,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1827 4),(R Z6928 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),(R Z7536 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R Z5263 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),(R Z6956 u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2789 117),(R Z7587 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3884,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1155,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1155,Z1155⟩,⟨(R u57 Z2100 57),(R (R Z7114 u74 74) u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2950 57),(R Z7747 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4388,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1370 91),(R Z6348 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7269 u47 47),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3206,(R (R Z7852 u47 47) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z767,Z4656,Z767,Z767⟩,⟨Z1568,(R Z6838 u64 64),Z1568,Z1568⟩,⟨Z2665,(R Z7449 u110 110),Z2665,Z2665⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R (R Z5344 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1942,(R Z6997 u110 110),Z1942,Z1942⟩,⟨(R u120 Z2892 120),(R Z7639 u110 110),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4076 u79 79),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1177,(R (R Z5631 u32 32) u96 96),Z1177,Z1177⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R (R Z7157 u64 64) u74 74),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110)⟩,⟨(R u57 Z3001 57),(R Z7779 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4438 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1392 91),(R Z6553 u110 110),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2472,Z7300,Z2472,Z2472⟩,Z3263⟩,⟨⟨Z864,(R (R (R Z4982 u32 32) u79 79) u96 96),Z864,Z864⟩,⟨(R u65 Z1703 65),(R (R Z6880 u64 64) u110 110),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2703 120),(R Z7473 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3799,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,Z5407,Z1103,Z1103⟩,⟨(R Z1976 u110 110),(R Z7024 u47 47),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2908 120),(R Z7677 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4139 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u120 Z1224 120),Z5685,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2238 u108 108),(R Z7187 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3072,(R Z7802 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4462 u32 32) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1447,(R Z6712 u64 64),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7385 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3337⟩,⟨⟨Z913,(R (R Z5115 u32 32) u96 96),Z913,Z913⟩,⟨Z1782,Z6911,Z1782,Z1782⟩,⟨(R u53 Z2732 53),(R Z7508 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1123,Z5566,Z1123,Z1123⟩,⟨Z2041,(R Z7062 u74 74),Z2041,Z2041⟩,⟨(R u121 Z2931 121),(R Z7704 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4252,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,Z6065,Z1288,Z1288⟩,⟨(R Z2316 u47 47),(R Z7226 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7832 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4544 u103 103),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1505,Z6757,Z1505,Z1505⟩,⟨Z2608,(R Z7420 u47 47),Z2608,Z2608⟩,Z3385⟩,⟨⟨(R u4 Z973 4),Z5176,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),Z6935,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,(R Z7554 u47 47),Z2753,Z2753⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5289,Z1023,Z1023⟩,⟨(R u117 Z1914 117),(R Z6967 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),(R Z7601 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3930 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1160,Z1160⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7123 u74 74) u108 108),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2973 121),(R Z7756 u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4421 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1375 91),(R Z6437 u47 47),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2433,(R Z7282 u64 64),Z2433,Z2433⟩,Z3211⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4683,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u91 Z1592 91),(R Z6851 u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2674,Z7455,Z2674,Z2674⟩,Z3473⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,(R (R Z5349 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1949,Z7003,Z1949,Z1949⟩,⟨(R u120 Z2896 120),(R Z7648 u110 110),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4092 u79 79),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1181,(R (R Z5636 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2209,(R (R (R Z7164 u47 47) u74 74) u108 108),Z2209,Z2209⟩,⟨(R u57 Z3013 57),(R Z7784 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4443 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1410,(R Z6600 u64 64),Z1410,Z1410⟩,⟨Z2488,(R Z7317 u47 47),Z2488,Z2488⟩,Z3296⟩,⟨⟨Z887,(R (R (R Z4986 u32 32) u79 79) u96 96),Z887,Z887⟩,⟨(R Z1736 u42 42),(R Z6892 u74 74),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u120 Z2709 120),(R Z7478 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3806,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1108,(R (R Z5513 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1990,(R (R Z7030 u64 64) u108 108),Z1990,Z1990⟩,⟨(R u57 Z2914 57),(R (R Z7682 u47 47) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z334,Z4167,Z334,Z334⟩,⟨(R u57 Z1244 57),(R Z5750 u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2247,Z7193,Z2247,Z2247⟩,⟨Z3087,(R (R Z7816 u47 47) u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4466 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1472,Z6719,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7392 u47 47) u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3352⟩,⟨⟨Z917,(R (R Z5120 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1813 u103 103),Z6915,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2739 117),(R Z7518 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1127,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1127,Z1127⟩,⟨(R Z2055 u56 56),(R Z7071 u74 74),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2935 121),(R Z7719 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4264 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,(R Z6098 u64 64),Z1302,Z1302⟩,⟨(R Z2321 u47 47),(R Z7244 u110 110),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7837 u47 47) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z710,Z4596,Z710,Z710⟩,⟨(R (R Z1521 u14 14) u32 32),Z6784,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2613,(R Z7430 u110 110),Z2613,Z2613⟩,Z3417⟩,⟨⟨(R u4 Z982 4),(R (R Z5222 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z6939,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),(R Z7562 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1036 53),Z5310,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1928,Z6976,Z1928,Z1928⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7615 u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4059 u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1164,(R (R Z5622 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u121 Z2125 121),(R (R Z7132 u74 74) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2977 121),(R (R Z7762 u64 64) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4425 u32 32) u96 96) u103 103),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1384 91),(R Z6492 u64 64),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2450 u79 79),(R (R Z7289 u64 64) u110 110),(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u78 Z799 78),Z4704,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1659,(R Z6866 u47 47),Z1659,Z1659⟩,⟨Z2690,Z7459,Z2690,Z2690⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3780,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z5355,Z1088,Z1088⟩,⟨Z1963,(R Z7008 u64 64),Z1963,Z1963⟩,⟨(R u120 Z2900 120),(R Z7657 u47 47),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4112 u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1205 u56 56),(R (R Z5641 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2215 u47 47),Z7173,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7789 u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4448 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z6672 u64 64),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7350 u47 47),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,(R u120 Z3304 120)⟩,⟨⟨Z895,(R Z5000 u79 79),Z895,Z895⟩,⟨(R u106 Z1746 106),Z6901,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2722 53),(R (R Z7482 u64 64) u108 108),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3833,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1115,(R (R Z5518 u32 32) u96 96),Z1115,Z1115⟩,⟨(R Z2001 u47 47),(R Z7034 u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2920 57),Z7688,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4204 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),Z5825,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,(R Z7197 u108 108),Z2259,Z2259⟩,⟨Z3096,Z7821,Z3096,Z3096⟩⟩,⟨⟨(R u78 Z680 78),Z4487,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1484,(R Z6726 u108 108),Z1484,Z1484⟩,⟨Z2582,(R (R Z7396 u47 47) u64 64),Z2582,Z2582⟩,Z3359⟩,⟨⟨(R u91 Z945 91),(R (R Z5125 u32 32) u96 96),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1817 u103 103),Z6921,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2744 117),(R Z7528 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3876,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1134,(R (R Z5592 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u120 Z2070 120),(R (R Z7078 u74 74) u110 110),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2941 121),(R (R Z7727 u47 47) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4296,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1325,(R Z6222 u47 47),Z1325,Z1325⟩,⟨(R Z2344 u110 110),(R Z7253 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3177,(R Z7842 u64 64),Z3177,Z3177⟩⟩,⟨⟨Z717,Z4616,Z717,Z717⟩,⟨(R u78 Z1534 78),(R Z6792 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2639,Z7435,Z2639,Z2639⟩,Z3424⟩,⟨⟨(R u4 Z989 4),(R (R Z5239 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z6943 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7567,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1006 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z6949,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2786 117),(R Z7584 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z1143,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1143,Z1143⟩,⟨(R Z2078 u103 103),(R (R Z7091 u74 74) u110 110),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2946,(R Z7738 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4372 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1339 u74 74),Z6309,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2351,(R Z7262 u47 47),Z2351,Z2351⟩,⟨(R Z3182 u64 64),(R (R Z7849 u47 47) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z731 u47 47),Z4644,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R Z1548 u96 96),(R Z6828 u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2660,Z7444,Z2660,Z2660⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R (R Z5340 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1938,(R Z6989 u47 47),Z1938,Z1938⟩,⟨(R u117 Z2847 117),(R (R Z7627 u47 47) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z244,(R (R (R Z4070 u32 32) u79 79) u96 96),Z244,Z244⟩,⟨Z1174,(R (R Z5627 u32 32) u96 96),Z1174,Z1174⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R Z7142 u47 47) u74 74),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7768 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4435 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1389 91),Z6541,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2465,Z7296,Z2465,Z2465⟩,Z3258⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R (R Z6875 u47 47) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2697 120),(R Z7469 u108 108),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3791,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,Z5361,Z1100,Z1100⟩,⟨Z1973,(R Z7021 u64 64),Z1973,Z1973⟩,⟨(R u120 Z2905 120),(R Z7673 u108 108),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z301,(R Z4120 u79 79),Z301,Z301⟩,⟨(R u120 Z1215 120),(R (R Z5650 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2235,Z7181,Z2235,Z2235⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7794 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z599,(R (R Z4459 u32 32) u96 96),Z599,Z599⟩,⟨(R u91 Z1430 91),(R Z6696 u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3323⟩,⟨⟨Z905,Z5081,Z905,Z905⟩,⟨Z1765,Z6908,Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R (R Z7487 u47 47) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1120,Z5560,Z1120,Z1120⟩,⟨Z2034,(R Z7044 u74 74),Z2034,Z2034⟩,⟨(R u57 Z2928 57),Z7699,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4232,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5914,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2268 u42 42),(R Z7211 u110 110),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7827 u47 47) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4528 u103 103),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1498,(R (R Z6745 u47 47) u74 74),Z1498,Z1498⟩,⟨Z2602,Z7402,Z2602,Z2602⟩,Z3380⟩,⟨⟨(R u91 Z961 91),(R Z5146 u103 103),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1828 4),(R Z6929 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2750 117),(R Z7549 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R Z5265 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z6957,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,(R Z7593 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z182 1),Z3885,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1156,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1156,Z1156⟩,⟨(R u57 Z2102 57),(R (R Z7117 u64 64) u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),(R Z7753 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4400,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1372 91),Z6361,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7275 u47 47),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,(R Z3207 u110 110)⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4667,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1569,(R Z6847 u64 64),Z1569,Z1569⟩,⟨Z2666,(R Z7450 u47 47),Z2666,Z2666⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R (R Z5345 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1945,(R Z6998 u47 47),Z1945,Z1945⟩,⟨(R u120 Z2893 120),Z7641,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4087 u79 79),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1178,(R (R Z5632 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2189,(R (R Z7159 u74 74) u110 110),Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R Z7781 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4439 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1393 91),Z6561,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7303 u110 110),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,(R u120 Z3292 120)⟩,⟨⟨Z869,(R (R (R Z4983 u32 32) u79 79) u96 96),Z869,Z869⟩,⟨Z1706,(R (R Z6882 u47 47) u64 64),Z1706,Z1706⟩,⟨(R u120 Z2704 120),(R Z7474 u108 108),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3800,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1104,(R (R Z5509 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1978,(R Z7026 u64 64),Z1978,Z1978⟩,⟨(R u120 Z2909 120),(R (R Z7678 u108 108) u110 110),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4140 u32 32) u96 96),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1229 u96 96),(R Z5727 u103 103),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2239 u108 108),Z7190,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3073 u64 64),(R Z7807 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4463 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1469,Z6714,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7387 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3339⟩,⟨⟨Z914,(R (R (R Z5116 u32 32) u96 96) u103 103),Z914,Z914⟩,⟨Z1789,(R Z6912 u108 108),Z1789,Z1789⟩,⟨(R u53 Z2735 53),(R Z7511 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3862,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1124,Z5570,Z1124,Z1124⟩,⟨(R Z2051 u56 56),(R (R Z7064 u74 74) u110 110),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2932 121),(R Z7711 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4261 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1289,(R Z6085 u110 110),Z1289,Z1289⟩,⟨(R Z2318 u47 47),(R Z7234 u110 110),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7834 u47 47) u108 108),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z706,(R Z4548 u103 103),Z706,Z706⟩,⟨Z1507,(R Z6761 u47 47),Z1507,Z1507⟩,⟨Z2609,Z7423,Z2609,Z2609⟩,Z3412⟩,⟨⟨(R u4 Z976 4),Z5185,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),Z6936,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),(R (R Z7557 u108 108) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3730,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),Z5290,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1917 117),(R Z6968 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2820 53),(R Z7602 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3938,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,(R (R Z5617 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7124 u74 74) u110 110),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2974 121),(R Z7758 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4422 u32 32) u96 96),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1377 91),(R Z6440 u47 47),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2439,(R Z7285 u108 108),Z2439,Z2439⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z783 u32 32),Z4684,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1594,(R Z6852 u110 110),Z1594,Z1594⟩,⟨Z2675,(R Z7456 u108 108),Z2675,Z2675⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3775,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R (R Z5350 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1951,(R Z7005 u110 110),Z1951,Z1951⟩,⟨(R u120 Z2897 120),(R Z7649 u47 47),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z264,(R Z4096 u79 79),Z264,Z264⟩,⟨Z1182,(R (R Z5637 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2210 u47 47),(R (R (R Z7167 u47 47) u74 74) u110 110),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3026 121),(R Z7786 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4444 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6644 u47 47),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2489,(R Z7329 u47 47),Z2489,Z2489⟩,(R u120 Z3298 120)⟩,⟨⟨Z888,(R (R (R Z4988 u32 32) u79 79) u96 96),Z888,Z888⟩,⟨(R Z1738 u42 42),(R (R Z6897 u74 74) u110 110),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u120 Z2710 120),(R (R Z7479 u108 108) u110 110),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3546⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3808,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1110,(R (R Z5514 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1996,(R (R Z7031 u47 47) u110 110),Z1996,Z1996⟩,⟨(R u57 Z2916 57),(R (R Z7684 u64 64) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4172,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1253 57),(R Z5752 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2248,Z7194,Z2248,Z2248⟩,⟨Z3089,(R Z7817 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4467 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1473,Z6721,Z1473,Z1473⟩,⟨Z2560,(R Z7393 u110 110),Z2560,Z2560⟩,Z3353⟩,⟨⟨(R Z938 u27 27),(R (R Z5121 u32 32) u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1814 u103 103),(R Z6916 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2740 117),Z7522,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3599⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3873,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1128,(R (R Z5589 u32 32) u96 96),Z1128,Z1128⟩,⟨(R Z2056 u56 56),(R Z7072 u74 74),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2937 121),(R Z7720 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4272 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1305,(R Z6100 u64 64),Z1305,Z1305⟩,⟨Z2334,(R Z7245 u47 47),Z2334,Z2334⟩,⟨Z3158,(R Z7838 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z711,Z4600,Z711,Z711⟩,⟨(R (R Z1523 u14 14) u32 32),Z6787,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2623,(R Z7431 u47 47),Z2623,Z2623⟩,Z3418⟩,⟨⟨(R u4 Z984 4),(R (R Z5235 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z6940,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),(R (R Z7563 u64 64) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),Z5312,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1929,(R Z6978 u110 110),Z1929,Z1929⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7617 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4060 u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1165,(R (R Z5623 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u121 Z2126 121),(R (R Z7133 u74 74) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7763 u47 47) u110 110),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z515,(R (R (R Z4426 u32 32) u96 96) u103 103),Z515,Z515⟩,⟨(R u91 Z1385 91),Z6493,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7290 u47 47),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,(R Z3237 u47 47)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4732,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u1 Z1663 1),(R Z6868 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2691 u56 56),(R Z7460 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3784,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,Z5356,Z1090,Z1090⟩,⟨Z1966,(R Z7015 u64 64),Z1966,Z1966⟩,⟨(R u120 Z2901 120),(R Z7659 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z277,(R Z4115 u79 79),Z277,Z277⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5642 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2228,Z7176,Z2228,Z2228⟩,⟨(R u121 Z3036 121),(R (R Z7790 u64 64) u108 108),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4449 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1422 91),(R (R Z6676 u108 108) u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7358 u110 110),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,(R u120 Z3307 120)⟩,⟨⟨Z897,(R Z5026 u79 79),Z897,Z897⟩,⟨(R u106 Z1749 106),Z6902,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2724 53),(R (R Z7483 u47 47) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3835,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1116,(R (R Z5519 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2003 u47 47),(R (R Z7035 u47 47) u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2921 57),Z7691,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4208,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),Z5829,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,(R Z7198 u110 110),Z2261,Z2261⟩,⟨(R Z3099 u108 108),(R Z7822 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u78 Z681 78),Z4491,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1487,(R Z6727 u110 110),Z1487,Z1487⟩,⟨Z2583,(R Z7397 u64 64),Z2583,Z2583⟩,Z3372⟩,⟨⟨(R u91 Z948 91),(R (R Z5126 u32 32) u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1818,Z6923,Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R Z7530 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3877,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,(R (R Z5593 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2071,(R (R Z7079 u47 47) u74 74),Z2071,Z2071⟩,⟨(R u121 Z2942 121),(R Z7728 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z387,Z4303,Z387,Z387⟩,⟨(R Z1335 u74 74),(R Z6224 u47 47),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R Z2345 u110 110),(R Z7254 u47 47),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3178,(R (R (R Z7843 u47 47) u108 108) u110 110),Z3178,Z3178⟩⟩,⟨⟨Z719,Z4624,Z719,Z719⟩,⟨(R u78 Z1536 78),(R Z6802 u110 110),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2646,(R Z7439 u108 108),Z2646,Z2646⟩,Z3427⟩,⟨⟨(R u4 Z990 4),(R (R Z5240 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z6944,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7574 u110 110),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3718,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1008 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),Z6952,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),(R Z7585 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3882,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1146,Z1146⟩,⟨Z2083,(R (R Z7092 u47 47) u74 74),Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z7739,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4376,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u74 74),(R Z6336 u110 110),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2356,Z7263,Z2356,Z2356⟩,⟨Z3183,(R (R (R Z7850 u47 47) u64 64) u110 110),Z3183,Z3183⟩⟩,⟨⟨Z758,Z4647,Z758,Z758⟩,⟨Z1553,Z6830,Z1553,Z1553⟩,⟨Z2661,Z7447,Z2661,Z2661⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,(R Z6991 u64 64),Z1939,Z1939⟩,⟨(R u120 Z2890 120),(R (R Z7629 u64 64) u110 110),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4071 u32 32) u79 79) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1175,(R (R Z5629 u32 32) u96 96),Z1175,Z1175⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z7144 u64 64) u74 74),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z2999,(R Z7773 u47 47),Z2999,Z2999⟩⟩,⟨⟨Z546,(R (R Z4436 u32 32) u96 96),Z546,Z546⟩,⟨(R u91 Z1390 91),Z6545,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2467,Z7298,Z2467,Z2467⟩,Z3259⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R (R Z6877 u64 64) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2698 120),(R Z7471 u47 47),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3794,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R Z5371 u103 103),Z1101,Z1101⟩,⟨(R Z1974 u110 110),(R Z7022 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2906 120),(R Z7674 u110 110),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z302,(R (R Z4137 u32 32) u96 96),Z302,Z302⟩,⟨(R u120 Z1218 120),(R (R Z5651 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2236 u108 108),(R Z7184 u110 110),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7795 u47 47) u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z612,(R (R Z4460 u32 32) u96 96),Z612,Z612⟩,⟨Z1436,(R (R Z6705 u47 47) u64 64),Z1436,Z1436⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7380 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3327⟩,⟨⟨Z908,(R (R Z5102 u32 32) u96 96),Z908,Z908⟩,⟨Z1771,Z6909,Z1771,Z1771⟩,⟨(R u53 Z2729 53),(R Z7488 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3859,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1121,Z5563,Z1121,Z1121⟩,⟨Z2035,(R (R Z7048 u74 74) u108 108),Z2035,Z2035⟩,⟨(R u57 Z2929 57),(R Z7701 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4236,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),Z5989,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z7212 u47 47),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7829 u64 64) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4532 u103 103),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1499,(R (R Z6747 u64 64) u74 74),Z1499,Z1499⟩,⟨Z2606,(R Z7407 u110 110),Z2606,Z2606⟩,Z3382⟩,⟨⟨Z966,Z5163,Z966,Z966⟩,⟨(R u4 Z1831 4),(R Z6931 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7551 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R Z5266 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R Z6958 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2817 53),(R Z7594 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3886,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1157,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7119 u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),(R Z7754 u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4404,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u91 Z1373 91),(R Z6386 u110 110),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2428,(R Z7277 u64 64),Z2428,Z2428⟩,(R Z3208 u110 110)⟩,⟨⟨(R Z780 u14 14),Z4671,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1573,Z6848,Z1573,Z1573⟩,⟨Z2668,Z7451,Z2668,Z2668⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R (R Z5346 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1947,Z6999,Z1947,Z1947⟩,⟨(R u120 Z2894 120),(R Z7642 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4088 u79 79),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1179,(R (R Z5633 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2198,(R (R Z7160 u47 47) u74 74),Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z7782 u108 108),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4440 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,(R Z6568 u64 64),Z1394,Z1394⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7304 u47 47),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3293⟩,⟨⟨Z882,(R (R (R Z4984 u32 32) u79 79) u96 96),Z882,Z882⟩,⟨Z1712,(R Z6884 u74 74),Z1712,Z1712⟩,⟨(R u120 Z2705 120),(R Z7475 u110 110),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1105,Z1105⟩,⟨Z1981,(R (R Z7027 u108 108) u110 110),Z1981,Z1981⟩,⟨(R u120 Z2910 120),(R (R Z7679 u47 47) u108 108),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4143,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1235,(R Z5730 u103 103),Z1235,Z1235⟩,⟨(R Z2240 u108 108),Z7191,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3074 u64 64),(R (R Z7808 u108 108) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4464 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1470,Z6716,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7388 u108 108) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3341⟩,⟨⟨Z915,(R (R Z5118 u32 32) u96 96),Z915,Z915⟩,⟨Z1799,(R Z6913 u110 110),Z1799,Z1799⟩,⟨(R u53 Z2736 53),Z7513,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3863,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,Z5576,Z1125,Z1125⟩,⟨Z2052,(R (R Z7065 u47 47) u74 74),Z2052,Z2052⟩,⟨(R u121 Z2933 121),(R Z7715 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4262 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1299,(R Z6088 u110 110),Z1299,Z1299⟩,⟨(R Z2319 u47 47),(R Z7235 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7835 u108 108),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z707,(R Z4552 u103 103),Z707,Z707⟩,⟨Z1509,(R Z6763 u64 64),Z1509,Z1509⟩,⟨Z2610,Z7428,Z2610,Z2610⟩,Z3413⟩,⟨⟨(R u4 Z978 4),Z5190,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),Z6937,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),(R (R Z7558 u47 47) u108 108),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1030 53),Z5292,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1919 u103 103),(R Z6970 u64 64),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2821 53),(R Z7609 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3950,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1162,(R (R Z5618 u32 32) u96 96),Z1162,Z1162⟩,⟨(R u121 Z2121 121),(R Z7128 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7759 u108 108) u110 110),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4423 u32 32) u96 96),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1379 91),(R Z6448 u64 64),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2448 u103 103),(R (R Z7286 u64 64) u108 108),(R Z2448 u103 103),(R Z2448 u103 103)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4688,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u91 Z1597 91),(R Z6853 u47 47),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2681,(R Z7457 u110 110),Z2681,Z2681⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3776,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1081,(R (R Z5351 u32 32) u96 96),Z1081,Z1081⟩,⟨Z1954,(R Z7006 u47 47),Z1954,Z1954⟩,⟨(R u120 Z2898 120),(R Z7651 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4103 u79 79),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1185,(R (R Z5638 u32 32) u96 96),Z1185,Z1185⟩,⟨(R Z2212 u47 47),(R (R (R Z7169 u64 64) u74 74) u110 110),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3027 121),(R (R Z7787 u108 108) u110 110),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4445 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z6652 u64 64),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2490,(R Z7342 u64 64),Z2490,Z2490⟩,(R u120 Z3301 120)⟩,⟨⟨Z891,(R (R (R Z4989 u32 32) u79 79) u96 96),Z891,Z891⟩,⟨(R u106 Z1740 106),(R (R Z6898 u47 47) u74 74),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2716,(R (R Z7480 u47 47) u108 108),Z2716,Z2716⟩,Z3547⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3823,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1113,(R (R Z5515 u32 32) u96 96),Z1113,Z1113⟩,⟨(R Z1998 u47 47),(R Z7032 u110 110),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2917 57),(R (R Z7686 u47 47) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4202 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1254 57),Z5806,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2250,Z7195,Z2250,Z2250⟩,⟨Z3091,(R Z7818 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4468 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1476,Z6722,Z1476,Z1476⟩,⟨Z2576,(R (R Z7394 u64 64) u110 110),Z2576,Z2576⟩,Z3355⟩,⟨⟨(R Z941 u27 27),(R (R Z5122 u32 32) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1815,Z6917,Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z7525,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3874,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1129,(R (R Z5590 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2067,(R Z7073 u74 74),Z2067,Z2067⟩,⟨(R u121 Z2938 121),(R Z7722 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4280,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1310,(R Z6129 u74 74),Z1310,Z1310⟩,⟨Z2336,(R Z7247 u64 64),Z2336,Z2336⟩,⟨Z3175,(R (R Z7839 u64 64) u110 110),Z3175,Z3175⟩⟩,⟨⟨Z713,Z4604,Z713,Z713⟩,⟨Z1531,(R Z6788 u108 108),Z1531,Z1531⟩,⟨Z2634,(R Z7433 u64 64),Z2634,Z2634⟩,Z3420⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),(R Z6941 u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2763 53),(R (R Z7565 u47 47) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1039 53),(R (R Z5327 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1933,(R Z6981 u64 64),Z1933,Z1933⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7620 u47 47),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4067 u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1167,(R (R Z5624 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u121 Z2128 121),(R (R Z7136 u64 64) u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2979 121),(R Z7764 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4427 u32 32) u96 96) u103 103),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1386 91),(R Z6520 u110 110),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z7291 u47 47) u64 64),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3243⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),(R Z6871 u47 47),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2692 u56 56),(R Z7463 u108 108),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3786,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,Z5357,Z1093,Z1093⟩,⟨Z1969,(R Z7018 u110 110),Z1969,Z1969⟩,⟨(R u120 Z2902 120),(R Z7666 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z281,(R Z4116 u79 79),Z281,Z281⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5644 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2230,Z7177,Z2230,Z2230⟩,⟨(R u121 Z3037 121),(R (R Z7791 u47 47) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4450 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1423 91),(R (R Z6680 u47 47) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7361 u64 64),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,(R Z3313 u96 96)⟩,⟨⟨Z899,(R (R Z5060 u32 32) u96 96),Z899,Z899⟩,⟨(R u106 Z1752 106),Z6905,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2725 53),(R Z7484 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3837,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1117,(R (R Z5520 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2030,(R Z7036 u64 64),Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R Z7693 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4220,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),Z5837,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u42 42),(R Z7199 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3100,(R (R Z7824 u47 47) u108 108),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z686 78),Z4512,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1495,(R Z6730 u64 64),Z1495,Z1495⟩,⟨Z2585,Z7399,Z2585,Z2585⟩,Z3373⟩,⟨⟨(R u91 Z952 91),Z5130,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1822 4),Z6924,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),Z7533,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3878,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1137,(R (R Z5595 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u120 Z2072 120),(R (R Z7081 u64 64) u74 74),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2943 121),(R (R Z7729 u64 64) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4369 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,(R Z6232 u64 64),Z1336,Z1336⟩,⟨(R Z2346 u110 110),(R Z7256 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3179 u64 64),(R (R Z7844 u108 108) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z722,Z4626,Z722,Z722⟩,⟨(R u78 Z1543 78),(R Z6803 u47 47),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2649,(R Z7440 u110 110),Z2649,Z2649⟩,Z3441⟩,⟨⟨(R u68 Z999 68),(R (R Z5241 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1865 u108 108),(R Z6945 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7575 u47 47),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),(R Z5260 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),(R Z6955 u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2788 117),Z7586,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3883,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,(R (R (R Z5601 u32 32) u96 96) u103 103),Z1153,Z1153⟩,⟨(R u57 Z2095 57),(R (R Z7103 u74 74) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),(R Z7740 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4380 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1368 91),(R Z6340 u47 47),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2362,(R Z7264 u64 64),Z2362,Z2362⟩,⟨(R Z3205 u110 110),(R (R Z7851 u64 64) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z765,Z4655,Z765,Z765⟩,⟨Z1567,(R Z6836 u47 47),Z1567,Z1567⟩,⟨Z2663,(R Z7448 u108 108),Z2663,Z2663⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R (R Z5343 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1940,Z6992,Z1940,Z1940⟩,⟨(R u120 Z2891 120),(R (R Z7631 u47 47) u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4072 u32 32) u79 79) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1176,(R (R Z5630 u32 32) u96 96),Z1176,Z1176⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R Z7155 u47 47) u74 74),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u57 Z3000 57),(R Z7778 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4437 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1391 91),(R Z6549 u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2469,Z7299,Z2469,Z2469⟩,Z3261⟩,⟨⟨Z859,(R (R (R (R Z4980 u32 32) u79 79) u96 96) u103 103),Z859,Z859⟩,⟨(R u65 Z1700 65),(R (R Z6878 u47 47) u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2699 120),Z7472,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3797,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1102,Z5401,Z1102,Z1102⟩,⟨(R Z1975 u110 110),(R Z7023 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 Z2907 120),(R Z7675 u47 47),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z303,(R (R Z4138 u32 32) u96 96),Z303,Z303⟩,⟨(R u120 Z1221 120),(R (R Z5652 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2237 u108 108),(R Z7185 u47 47),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3052,(R Z7796 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z615,(R (R Z4461 u32 32) u96 96),Z615,Z615⟩,⟨(R Z1446 u96 96),(R (R Z6708 u47 47) u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7382 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3331⟩,⟨⟨Z911,Z5108,Z911,Z911⟩,⟨Z1777,Z6910,Z1777,Z1777⟩,⟨(R u53 Z2731 53),(R Z7500 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1122,Z5564,Z1122,Z1122⟩,⟨Z2039,(R (R Z7050 u47 47) u74 74),Z2039,Z2039⟩,⟨(R u121 Z2930 121),(R Z7702 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4248,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),Z6061,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2302,(R Z7224 u47 47),Z2302,Z2302⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7831 u47 47) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z4536 u103 103),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1500,Z6755,Z1500,Z1500⟩,⟨Z2607,(R Z7408 u47 47),Z2607,Z2607⟩,Z3384⟩,⟨⟨Z970,Z5169,Z970,Z970⟩,⟨(R u4 Z1833 4),Z6934,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),(R Z7553 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),Z5282,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),Z6961,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2818 53),(R Z7596 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3898 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7122 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2955 57),(R Z7755 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4419,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1374 91),Z6409,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2430,(R Z7280 u47 47),Z2430,Z2430⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z4676,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u91 Z1590 91),Z6849,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2670,(R Z7452 u64 64),Z2670,Z2670⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R (R Z5347 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1948,(R Z7000 u64 64),Z1948,Z1948⟩,⟨(R u120 Z2895 120),Z7643,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4091 u79 79),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1180,(R (R Z5635 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2204,(R (R Z7162 u64 64) u74 74),Z2204,Z2204⟩,⟨(R u57 Z3011 57),(R Z7783 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4442 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1409,(R Z6592 u47 47),Z1409,Z1409⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7306 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,(R u120 Z3295 120)⟩,⟨⟨Z885,(R (R (R Z4985 u32 32) u79 79) u96 96),Z885,Z885⟩,⟨(R Z1734 u42 42),(R Z6887 u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2706,(R Z7476 u47 47),Z2706,Z2706⟩,Z3542⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3803,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,(R (R Z5512 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1984,(R (R Z7028 u47 47) u108 108),Z1984,Z1984⟩,⟨(R u120 Z2911 120),(R (R Z7681 u64 64) u108 108),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4156,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),(R Z5742 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z7192,Z2241,Z2241⟩,⟨(R Z3075 u64 64),(R (R Z7814 u64 64) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4465 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1471,Z6717,Z1471,Z1471⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7389 u47 47) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3351⟩,⟨⟨Z916,(R (R Z5119 u32 32) u96 96),Z916,Z916⟩,⟨Z1805,(R Z6914 u47 47),Z1805,Z1805⟩,⟨(R u117 Z2737 117),Z7516,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3866,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1126,Z5584,Z1126,Z1126⟩,⟨(R Z2054 u56 56),(R Z7068 u74 74),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2934 121),(R Z7717 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4263 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1300,(R Z6089 u47 47),Z1300,Z1300⟩,⟨Z2320,(R Z7237 u64 64),Z2320,Z2320⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7836 u64 64) u108 108),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z708,Z4592,Z708,Z708⟩,⟨Z1518,(R Z6778 u64 64),Z1518,Z1518⟩,⟨Z2611,(R Z7429 u108 108),Z2611,Z2611⟩,Z3415⟩,⟨⟨(R u4 Z980 4),(R (R Z5195 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z6938,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),(R (R Z7561 u47 47) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),Z5302,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,Z6972,Z1924,Z1924⟩,⟨(R u53 Z2822 53),(R Z7611 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4055 u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1163,(R (R Z5619 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u121 Z2123 121),(R Z7131 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2976 121),(R (R Z7760 u47 47) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z493,(R (R Z4424 u32 32) u96 96),Z493,Z493⟩,⟨(R u91 Z1381 91),Z6453,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z7287 u47 47) u110 110),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u78 Z797 78),Z4700,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6862 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2689 u56 56),(R Z7458 u47 47),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3778,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R Z5352 u103 103),Z1087,Z1087⟩,⟨Z1957,Z7007,Z1957,Z1957⟩,⟨(R u120 Z2899 120),(R Z7656 u110 110),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4104 u79 79),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1203 u32 32),(R (R Z5640 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2214 u47 47),(R (R (R Z7171 u47 47) u64 64) u74 74),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3028 121),(R (R Z7788 u47 47) u108 108),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4446 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1418 u27 27),(R Z6664 u47 47),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2500,(R Z7349 u110 110),Z2500,Z2500⟩,Z3302⟩,⟨⟨Z892,(R (R (R Z4990 u32 32) u79 79) u96 96),Z892,Z892⟩,⟨(R u106 Z1743 106),(R (R Z6900 u64 64) u74 74),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2721 53),(R Z7481 u108 108),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3830,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1114,(R (R Z5516 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z1999 u47 47),(R (R Z7033 u64 64) u110 110),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z2918 57),(R Z7687 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4203 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5810,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2252,Z7196,Z2252,Z2252⟩,⟨Z3093,(R Z7820 u47 47),Z3093,Z3093⟩⟩,⟨⟨(R Z651 u79 79),(R Z4472 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1481,Z6725,Z1481,Z1481⟩,⟨Z2581,(R Z7395 u47 47),Z2581,Z2581⟩,Z3357⟩,⟨⟨(R Z942 u27 27),(R (R Z5124 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1816 u103 103),Z6920,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2743 117),(R Z7527 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3604⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3875,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1131,(R (R Z5591 u32 32) u96 96),Z1131,Z1131⟩,⟨(R u120 Z2068 120),(R (R Z7077 u74 74) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2940 121),(R (R Z7724 u47 47) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4291,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1313,Z6193,Z1313,Z1313⟩,⟨(R Z2342 u110 110),Z7248,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3176,(R (R Z7841 u47 47) u64 64),Z3176,Z3176⟩⟩,⟨⟨Z716,Z4612,Z716,Z716⟩,⟨(R u78 Z1532 78),(R Z6790 u47 47),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2635,Z7434,Z2635,Z2635⟩,Z3422⟩,⟨⟨(R u4 Z987 4),(R (R Z5238 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z6942 u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7566 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),Z5333,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1935,Z6982,Z1935,Z1935⟩,⟨(R u117 Z2843 117),(R Z7622 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4068 u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1169,(R (R Z5625 u32 32) u96 96),Z1169,Z1169⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z7139 u74 74),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7765 u64 64) u110 110),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u91 Z529 91),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1387 91),Z6533,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7292 u64 64),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3247⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z6873 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2693 120),(R Z7467 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3500⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨Z1097,Z5358,Z1097,Z1097⟩,⟨(R Z1971 u110 110),(R Z7019 u47 47),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2903 120),(R Z7670 u47 47),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z289,(R Z4118 u79 79),Z289,Z289⟩,⟨Z1211,(R (R Z5645 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2233,Z7179,Z2233,Z2233⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7792 u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4452 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1424 91),(R (R Z6685 u64 64) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2504 u110 110),(R Z7366 u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3317⟩,⟨⟨Z901,(R (R Z5075 u32 32) u96 96),Z901,Z901⟩,⟨(R u106 Z1755 106),Z6906,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2726 53),(R (R Z7485 u64 64) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3840,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1118,Z5530,Z1118,Z1118⟩,⟨Z2031,(R Z7038 u74 74),Z2031,Z2031⟩,⟨(R u57 Z2926 57),(R Z7694 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4224,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5861,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2266 u42 42),Z7200,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3101 u108 108),(R Z7825 u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4520 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1496,(R Z6734 u74 74),Z1496,Z1496⟩,⟨Z2598,Z7400,Z2598,Z2598⟩,Z3375⟩,⟨⟨(R u91 Z954 91),Z5131,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1825 4),Z6925,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),(R Z7535 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1138,(R (R Z5596 u32 32) u96 96),Z1138,Z1138⟩,⟨(R u120 Z2073 120),(R Z7086 u74 74),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2944 121),(R (R Z7731 u47 47) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4370 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u74 74),Z6253,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2347,Z7259,Z2347,Z2347⟩,⟨(R Z3180 u64 64),(R (R (R Z7845 u64 64) u108 108) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z728 u47 47),Z4628,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u78 Z1545 78),(R Z6815 u47 47),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2658,(R Z7441 u47 47),Z2658,Z2658⟩,Z3443⟩,⟨⟨(R u68 Z1002 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z6946,Z1871,Z1871⟩,⟨(R u117 Z2784 117),Z7576,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29699 ok29699)
