import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s38851 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391803) (lf 8560009908611962896406) (lf 155653)) (node (lf 7046766631) (lf 1144034161180262490) (lf 140752387964976) (lf 7046766631)) (node (lf 1663115) (lf 9372026971011221946454) (lf 1663115) (lf 1663115)) (node (lf 2056363) (lf 16846143580) (lf 2056363) (lf 2056363))) (node (node (lf 1646737) (lf 3424615) (lf 1153011674895384602) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 963864884029112364) (lf 999917877283455038) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 1022413881831981068) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 999906878811570188) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 1080958476085460999) (lf 972865486348320800) (lf 10403094675)) (node (lf 12416606375) (lf 9371864819434403758126) (lf 12416606375) (lf 12416606375)) (node (lf 12765696388745191374922) (lf 1022413882771505178) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 136905641238713) (lf 792711605111881742) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214813711) (lf 139646903238714) (lf 8560172045895129923620) (lf 2214813711)) (node (lf 140750240546976) (lf 138546787418170) (lf 140750240546976) (lf 140750240546976)) (node (lf 108203214782563847118798886) (lf 1044959919931719728) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162371) (lf 1153011674492731412) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3342661) (lf 828744798835245078) (lf 1335431)) (node (lf 15637881001) (lf 131950321729636) (lf 101161244426296) (lf 15637881001)) (node (lf 130305886822541) (lf 9298194960918998990938) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177901) (lf 675616915288408076) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624270987) (lf 3539313) (lf 855768596964950042) (lf 13624270987)) (node (lf 105015105904783) (lf 9371864818334892130348) (lf 108857825820742) (lf 105015105904783)) (node (lf 48934106488855) (lf 1022405085873045518) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 1153049057351761932) (lf 2056403) (lf 2056403))) (node (node (lf 5838659603) (lf 981880382318559239) (lf 1153029267484344352) (lf 5838659603)) (node (lf 1107989974287270054) (lf 9371954891426951331886) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1567305453124927564) (lf 1022418281220735008) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2072827) (lf 7969849201842958352398) (lf 2072827) (lf 2072827))) (node (node (lf 1297089471455625232) (lf 1035940073541779532) (lf 91265639612454) (lf 1297089471455625232)) (node (lf 13758931139) (lf 9150548943038434689100) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 108858295500860) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 81369229656084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3408215) (lf 855766398747000854) (lf 1613957)) (node (lf 1417261) (lf 1135033558861054054) (lf 122058541875260) (lf 1417261)) (node (lf 130855441318030) (lf 9371981940512506298464) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114718439) (lf 738667310071709708) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 1153049058291286042) (lf 7527046280383705464964)) (node (lf 11216124826914795126800) (lf 9298167914032467279916) (lf 122060286951512) (lf 11216124826914795126800)) (node (lf 9076798002144061571270) (lf 1022405086275698708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 675618015605342222) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 1144009971319816197) (lf 1044957170078908448) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 963882476215304250) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555735073) (lf 1130504672546062372) (lf 53332555735073) (lf 53332555735073)) (node (lf 139105000128748) (lf 122055320895502) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 8338730055520019054755) (lf 117656670470230) (lf 828759092486406192) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 1080976068271964236) (lf 15503777987) (lf 15503777987)) (node (lf 136904835915945) (lf 124807321092158) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359007) (lf 122055723450388) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598033) (lf 3195229) (lf 122055857766422) (lf 598033)) (node (lf 792728653582860428) (lf 1144050653720461432) (lf 1044953867785797692) (lf 792728653582860428)) (node (lf 101553901350691461164236816) (lf 1144052852273938532) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192074417) (lf 7231952416195958210572) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5435957261) (lf 139646903238663) (lf 792721500716531744) (lf 5435957261)) (node (lf 1466419) (lf 9372080991117006307372) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987383320) (lf 1022413882503069718) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2023639) (lf 720654009731645454) (lf 2023639) (lf 2023639))) (node (node (lf 6107389979) (lf 123154362794042) (lf 1153022670682914852) (lf 6107389979)) (node (lf 1564847) (lf 1008926169741606970) (lf 1564847) (lf 1564847)) (node (lf 140752589619360) (lf 1022424878693253158) (lf 140752589619360) (lf 140752589619360)) (node (lf 17249067261) (lf 6493974571253223391252) (lf 17249067261) (lf 17249067261))) (node (node (lf 10847144907794593103878) (lf 119855693725786) (lf 1153025970023153712) (lf 10847144907794593103878)) (node (lf 14564270279) (lf 9150566962934502342742) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 140752723689542) (lf 811083) (lf 811083)) (node (lf 3457325) (lf 693636812161368086) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 738672807629848598) (lf 548871)) (node (lf 3825606697) (lf 1035951068658057312) (lf 101161244262456) (lf 3825606697)) (node (lf 51132727140427) (lf 1008926170010091610) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194661) (lf 127558584352872) (lf 7584194661) (lf 7584194661))) (node (node (lf 7379454317793767374980) (lf 3342697) (lf 7010555466210603302938) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 1035922479140782124) (lf 1044939574134669374) (lf 91277957943849737030778894)) (node (lf 16443449541) (lf 1022424876948422668) (lf 16443449541) (lf 16443449541)) (node (lf 811059) (lf 972854491232206860) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 1116987274648551468) (lf 140748226265120) (lf 12013723795)) (node (lf 16577454265) (lf 9298122879135705120814) (lf 16577454265) (lf 16577454265)) (node (lf 12765696388194831515674) (lf 124804905173018) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141303956054201) (lf 828740402130911246) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 4228128783) (lf 963882479369502796) (lf 1044925280483409956) (lf 4228128783)) (node (lf 4765294659) (lf 1135033558256894010) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 124806918275128) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326211) (lf 792714903646765076) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3260743) (lf 1153022669743390742) (lf 1335443)) (node (lf 3959791659) (lf 136348502524004) (lf 1153040264211398712) (lf 3959791659)) (node (lf 129756131049612) (lf 9372026973210245202010) (lf 129756131049612) (lf 129756131049612)) (node (lf 1135039063399170220) (lf 6051252709085342334988) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1155085) (lf 3506547) (lf 8560145018799807512602) (lf 1155085)) (node (lf 8781505959783715651750) (lf 9298122878036193493036) (lf 1044943972181180486) (lf 8781505959783715651750)) (node (lf 12618104419007622332438) (lf 124804099702798) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1728691) (lf 999880490666328078) (lf 1728691) (lf 1728691))) (node (node (lf 963853893275631750) (lf 1008901983103090734) (lf 1153030366995988512) (lf 963853893275631750)) (node (lf 1107989973884518550) (lf 1135002771931299886) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101321435) (lf 1022425977802244128) (lf 15101321435) (lf 15101321435)) (node (lf 68727329366109) (lf 1153025967741452302) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15100813457) (lf 1117004865827602437) (lf 999903582021468198) (lf 15100813457)) (node (lf 56630687899719) (lf 8486484170782192386124) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 118753900298300) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162383) (lf 1044916484390223892) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3178841) (lf 7305793441184017317910) (lf 319495)) (node (lf 33538393350157) (lf 1117024657037197317) (lf 122058944577596) (lf 33538393350157)) (node (lf 53331750395977) (lf 9298276029010826690656) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 8560027917512914272268) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961448974183116652550) (lf 3539325) (lf 738678305187987488) (lf 9961448974183116652550)) (node (lf 132503030849709) (lf 1116987273641754668) (lf 140752388292696) (lf 132503030849709)) (node (lf 9076798002144061472918) (lf 81370504724500) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 5903651735997144842254) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805780629) (lf 112159112134714) (lf 1153012775078117412) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 1035940071326974010) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1585320401323032608) (lf 1022425978070679588) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 1720444884832141374) (lf 1153049057485979662) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 6778363941) (lf 1080981567239487574) (lf 855780690384879664) (lf 6778363941)) (node (lf 1646665) (lf 8855473095452583051340) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465768) (lf 124807723745348) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3244321) (lf 140747421220884) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3408225) (lf 140752387751958) (lf 79791760605869320014184452)) (node (lf 1062944631225090188) (lf 1144052852273938439) (lf 17180622908) (lf 1062944631225090188)) (node (lf 5839151123) (lf 9298276032309361573990) (lf 5839151123) (lf 5839151123)) (node (lf 141303419347121) (lf 1153022669072302092) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9731956877) (lf 918828890909671468) (lf 8560081971703559094304) (lf 9731956877)) (node (lf 1466515) (lf 1008901980485533742) (lf 1466515) (lf 1466515)) (node (lf 14564384921) (lf 137998776107030) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543863466164280) (lf 720654011073822734) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 119857170497674) (lf 126452763508794) (lf 972867685371576356) (lf 119857170497674)) (node (lf 12819308721) (lf 1117012562409111610) (lf 12819308721) (lf 12819308721)) (node (lf 811043) (lf 1044959919260631078) (lf 811043) (lf 811043)) (node (lf 141304358904033) (lf 7969714097152671875092) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11745435815) (lf 1080983766262743130) (lf 1153030368069730352) (lf 11745435815)) (node (lf 15638143177) (lf 9150593984532266614870) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 15235530832) (lf 1958125) (lf 1958125)) (node (lf 3211569) (lf 6051252714582900473878) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3244351) (lf 999890386807996438) (lf 548883)) (node (lf 11879653543) (lf 1135030259721961477) (lf 855785090444673080) (lf 11879653543)) (node (lf 51132458688525) (lf 9298167939321234718810) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501029) (lf 639588118269378572) (lf 8389501029) (lf 8389501029))) (node (node (lf 2885787659) (lf 3457387) (lf 999900282681229338) (lf 2885787659)) (node (lf 105015240155303) (lf 1144008871808286764) (lf 1153049060707205182) (lf 105015240155303)) (node (lf 134154915823812) (lf 138003608600588) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056437) (lf 140746884251660) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 1144008872412823596) (lf 999903581618815008) (lf 7748434236364146507923)) (node (lf 12819259559) (lf 8855419035764380090414) (lf 12819259559) (lf 12819259559)) (node (lf 1126021967331868826) (lf 1044959918455324698) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445854497302812229816) (lf 855761998687207438) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 4228046863) (lf 981896878013235276) (lf 140748494962724) (lf 4228046863)) (node (lf 14161600707) (lf 1144046255204073530) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 1022435875017654328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178761) (lf 1153018271562596372) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3490125) (lf 82468741283862) (lf 1089541)) (node (lf 3959775267) (lf 139646903238756) (lf 1044957171689521208) (lf 3959775267)) (node (lf 13624729743) (lf 1035951066443448416) (lf 13624729743) (lf 13624729743)) (node (lf 7584210991) (lf 720652911562194956) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797121270329483268) (lf 3424633) (lf 1044919782925271066) (lf 9887797121270329483268)) (node (lf 8781505959233624260750) (lf 8486484153190006341676) (lf 122060286918736) (lf 8781505959233624260750)) (node (lf 135804653084887) (lf 1022435872199081998) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131109) (lf 6124994650483552600078) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 1080959577006932014) (lf 1044923081460154400) (lf 3825410071)) (node (lf 1405189058262794264) (lf 9298194936729743179822) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14967070935) (lf 138003608764448) (lf 14967070935) (lf 14967070935)) (node (lf 14020088513050675347516) (lf 1153030365788028942) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2617548835) (lf 1135019265209892940) (lf 1153030367398641702) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 9371927886321861476428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 14898978876) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227925) (lf 8560145015501272629268) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3293529) (lf 891795195766030358) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 1144046255204073477) (lf 140750776483900) (lf 90673421238057828838834188)) (node (lf 62127843418129) (lf 1117019159478976612) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 1153012773467504652) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 783705509597364358) (lf 3441023) (lf 1153011675298037792) (lf 783705509597364358)) (node (lf 11879686313) (lf 9150620983040286703660) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769431) (lf 124804502519828) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 7231817309306648477710) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942553) (lf 117653516009479) (lf 7969786163542802956324) (lf 14563942553)) (node (lf 8389107757) (lf 1144026463994478650) (lf 8389107757) (lf 8389107757)) (node (lf 123710025179297) (lf 124809469263908) (lf 123710025179297) (lf 123710025179297)) (node (lf 141304358953151) (lf 7010438369321756573716) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 94569074278532) (lf 1117010363385823239) (lf 972874282441343024) (lf 94569074278532)) (node (lf 7047028807) (lf 9150666036628746534988) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621220008) (lf 140752723673156) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3195173) (lf 5903651740395191353366) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3375461) (lf 7231844337501482516506) (lf 1384583)) (node (lf 34637904994347) (lf 8264925065921484406828) (lf 999907981678657598) (lf 34637904994347)) (node (lf 1761491) (lf 9372063014101892137072) (lf 1761491) (lf 1761491)) (node (lf 1085498367919587504) (lf 76971988451340) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456909) (lf 981879285692973100) (lf 7305739403486046912544) (lf 11879456909)) (node (lf 4094107685) (lf 1116988373153038382) (lf 4094107685) (lf 4094107685)) (node (lf 15101272265) (lf 1022435872735952918) (lf 15101272265) (lf 15101272265)) (node (lf 141303956299993) (lf 8560009904213916385294) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10805747853) (lf 131948912001031) (lf 140748494700580) (lf 10805747853)) (node (lf 17248542897) (lf 1035951066443415610) (lf 17248542897) (lf 17248542897)) (node (lf 57731139018789) (lf 96763667513392) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224686305) (lf 6493992585651732906004) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 127005338427555) (lf 1117012563415990362) (lf 1044931877553176624) (lf 127005338427555)) (node (lf 6107537483) (lf 1135024762163855446) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 17181925456) (lf 1941675) (lf 1941675)) (node (lf 3375413) (lf 720658407778156566) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 7010555464011580047382) (lf 1204357)) (node (lf 12416524453) (lf 1144037459110920199) (lf 882806687403638840) (lf 12416524453)) (node (lf 51132458639373) (lf 1117012562409193562) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389500973) (lf 666609714691473420) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 3408241) (lf 972862187813437466) (lf 11476770955)) (node (lf 131404458762415) (lf 918828888695078956) (lf 122058944774212) (lf 131404458762415)) (node (lf 134154513055892) (lf 1022398488803180558) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056439) (lf 122055186677772) (lf 2056439) (lf 2056439))) (node (node (lf 1220755) (lf 918829990555516974) (lf 882793493264105504) (lf 1220755)) (node (lf 16577454247) (lf 1008901980754280494) (lf 16577454247) (lf 16577454247)) (node (lf 53332555817037) (lf 747685505717813280) (lf 53332555817037) (lf 53332555817037)) (node (lf 1024123) (lf 122055320633358) (lf 1024123) (lf 1024123))) (node (node (lf 1288063580033433614) (lf 112159112331340) (lf 8560081975002093977638) (lf 1288063580033433614)) (node (lf 11953832472922519257092) (lf 8043744298613848326220) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1908841) (lf 140754334187576) (lf 1908841) (lf 1908841)) (node (lf 3293449) (lf 999900282278576148) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3293521) (lf 1044917583901851670) (lf 565253)) (node (lf 11611234443) (lf 1080990363466727526) (lf 891817184522125372) (lf 11611234443)) (node (lf 16040648847) (lf 1144037459110953056) (lf 16040648847) (lf 16040648847)) (node (lf 16175194343) (lf 1153009474932572172) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552835723) (lf 3187075) (lf 122056126201882) (lf 112711552835723)) (node (lf 62125695688721) (lf 9371927868729675431980) (lf 127550328897616) (lf 62125695688721)) (node (lf 135804250415255) (lf 140752723230734) (lf 135804250415255) (lf 135804250415255)) (node (lf 958565) (lf 7231799294908138962958) (lf 958565) (lf 958565))) (node (node (lf 5972893717) (lf 1116988373152940039) (lf 1153040262600785952) (lf 5972893717)) (node (lf 16711622825) (lf 9372026949020989390894) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621479638) (lf 140754333990944) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1153060609606975724) (lf 140747018469390) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12013838499) (lf 981902375437156438) (lf 8560262118987189125158) (lf 12013838499)) (node (lf 14430052551) (lf 9150593979034708475980) (lf 14430052551) (lf 14430052551)) (node (lf 136905372803303) (lf 127558583386172) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162391) (lf 1153029266679037972) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335879) (lf 3440987) (lf 1044917583902015510) (lf 335879)) (node (lf 97318390243469) (lf 1135043453861691397) (lf 127550328799292) (lf 97318390243469)) (node (lf 12396644407632368042000) (lf 1135039055815114852) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13577312605488510992432) (lf 7969786150348663422988) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473615) (lf 95666437472263) (lf 6789194540624220913696) (lf 3288473615)) (node (lf 132503030833297) (lf 9298239971626505338924) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900407449987498056) (lf 140752723279892) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17114783959) (lf 999883789201260558) (lf 17114783959) (lf 17114783959))) (node (node (lf 3959644179) (lf 119852807700487) (lf 7010591500505180471332) (lf 3959644179)) (node (lf 69823216705583) (lf 1080981565829988410) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709958062240) (lf 1022413883576811558) (lf 123709958062240) (lf 123709958062240)) (node (lf 9445881521099734106302) (lf 8559964871516177481748) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 56628003266595) (lf 1144031962022789206) (lf 140749300006960) (lf 56628003266595)) (node (lf 5973352521) (lf 9372062994310682837068) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 124807858061382) (lf 909411) (lf 909411)) (node (lf 3309863) (lf 7231817313704694988822) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384581) (lf 3506533) (lf 720660608948895770) (lf 1384581)) (node (lf 34637904994319) (lf 9150368781461153497132) (lf 122058542022718) (lf 34637904994319)) (node (lf 14698602707) (lf 1022395190134030348) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 855760900383555596) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 1035922481221517356) (lf 1153022670414479392) (lf 1543675923)) (node (lf 11363716799950966112292) (lf 8043699246124900122670) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 16711884953) (lf 1044959918186889238) (lf 16711884953) (lf 16711884953)) (node (lf 141303956283625) (lf 1153012773601722382) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10738679948) (lf 138547391594554) (lf 1153025969217847332) (lf 10738679948)) (node (lf 17248493729) (lf 1144037459110920250) (lf 17248493729) (lf 17248493729)) (node (lf 107598678076771388835266596) (lf 1022425978875985968) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 17249018097) (lf 738671708118220820) (lf 17249018097) (lf 17249018097))) (node (node (lf 1384489) (lf 1135026961925505114) (lf 1153040263674527792) (lf 1384489)) (node (lf 14698520779) (lf 9298194958719975735382) (lf 14698520779) (lf 14698520779)) (node (lf 1958059) (lf 1044959922616074328) (lf 1958059) (lf 1958059)) (node (lf 3227961) (lf 720658409120333846) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 1153009475603660822) (lf 548869)) (node (lf 3288670245) (lf 123154228609120) (lf 1153049059767681072) (lf 3288670245)) (node (lf 14698504387) (lf 9298276023513268551766) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 127558583386204) (lf 1663147) (lf 1663147))) (node (node (lf 1384601) (lf 3457383) (lf 999890387076431898) (lf 1384601)) (node (lf 91277957880799342247591950) (lf 981879282807029804) (lf 8560262132181328658494) (lf 91277957880799342247591950)) (node (lf 14564352197) (lf 1022418279878557708) (lf 14564352197) (lf 14564352197)) (node (lf 974931) (lf 8560172032700990390284) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 1080958477629521964) (lf 87967104729120) (lf 12013707411)) (node (lf 12416606359) (lf 8043744282121173909550) (lf 12416606359) (lf 12416606359)) (node (lf 12765696388745191374874) (lf 1022418280818081818) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136905641107641) (lf 792711605917188110) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 4228128795) (lf 139646432919559) (lf 1153029267752779812) (lf 4228128795)) (node (lf 140750240481440) (lf 139646433263674) (lf 140750240481440) (lf 140750240481440)) (node (lf 108203214782563297027211302) (lf 140752723509296) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195139) (lf 1153012774004375572) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3162439) (lf 828744800177422358) (lf 1204363)) (node (lf 8560118009301034123428) (lf 131948912345095) (lf 122058139369528) (lf 8560118009301034123428)) (node (lf 129756131049668) (lf 9371981937213971415130) (lf 129756131049668) (lf 129756131049668)) (node (lf 16980484301) (lf 999881590043754508) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476885643) (lf 3359091) (lf 7969849208440028119066) (lf 11476885643)) (node (lf 105015105872015) (lf 8043744281021662281772) (lf 140750776565830) (lf 105015105872015)) (node (lf 12618104419557713788998) (lf 1022407284896333838) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056371) (lf 5534689832924518449166) (lf 2056371) (lf 2056371))) (node (node (lf 10256777027746147745798) (lf 981880385338818606) (lf 891800692518862880) (lf 10256777027746147745798)) (node (lf 1107989974287270038) (lf 1035923578652753966) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1567320846489067610) (lf 87967574491168) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2089211) (lf 855762000700489742) (lf 2089211) (lf 2089211))) (node (node (lf 1319065) (lf 1080976069681348684) (lf 122056931246118) (lf 1319065)) (node (lf 13758963909) (lf 9298122895628379537484) (lf 13758963909) (lf 13758963909)) (node (lf 62129454243881) (lf 124807857881148) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260685) (lf 972858889278554132) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3424599) (lf 999903580947726358) (lf 1105927)) (node (lf 26941055131661) (lf 1135033558995271782) (lf 1044939574134423612) (lf 26941055131661)) (node (lf 130856783528078) (lf 9150666047623862812768) (lf 130856783528078) (lf 130856783528078)) (node (lf 1958119) (lf 7969732107153134878732) (lf 1958119) (lf 1958119))) (node (node (lf 1171471) (lf 3441021) (lf 6493992592248802672672) (lf 1171471)) (node (lf 11216124826914795094032) (lf 9371954890327439704108) (lf 1044953867785830488) (lf 11216124826914795094032)) (node (lf 8191327264458147414166) (lf 1022407285298987028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523817079) (lf 999881590177972238) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780631) (lf 1144009971790233646) (lf 140752387833888) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 981896874993221690) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287299617) (lf 90166597746724) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089087) (lf 1044913185855602702) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 117656804687958) (lf 999900284157624368) (lf 1351717)) (node (lf 127008023044291) (lf 1117004865827799116) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803273) (lf 138003609010238) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490079) (lf 140747421122580) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335897) (lf 3277149) (lf 1044917583902113814) (lf 335897)) (node (lf 1062946280693907620) (lf 1144050653854679160) (lf 140751984590908) (lf 1062946280693907620)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 141303419363505) (lf 828739302619283468) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288604689) (lf 783720902088310828) (lf 7969786161343779700768) (lf 3288604689)) (node (lf 483379) (lf 918829986595946542) (lf 483379) (lf 483379)) (node (lf 15101272279) (lf 1022418280549646358) (lf 15101272279) (lf 15101272279)) (node (lf 2039929) (lf 7010483402019495477262) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 8926298170) (lf 855774093315112996) (lf 50031738707987)) (node (lf 2089151) (lf 119853479051322) (lf 2089151) (lf 2089151)) (node (lf 827491) (lf 124805710479398) (lf 827491) (lf 827491)) (node (lf 141304358969585) (lf 6789122476433113088020) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 96218610196643) (lf 119855827943514) (lf 882802289357127728) (lf 96218610196643)) (node (lf 15638012103) (lf 9298140915524447191126) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 140754334302278) (lf 811051) (lf 811051)) (node (lf 3522861) (lf 999883789738131478) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3195197) (lf 999889287296352278) (lf 155659)) (node (lf 7046832169) (lf 1080987064797626464) (lf 122058139205688) (lf 7046832169)) (node (lf 44535388921869) (lf 8486511200076538052698) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389533805) (lf 138004280361064) (lf 8389533805) (lf 8389533805))) (node (node (lf 1138699) (lf 3359083) (lf 999895884634652698) (lf 1138699)) (node (lf 97318524510375) (lf 1080958476085575724) (lf 140750239793214) (lf 97318524510375)) (node (lf 14564237461) (lf 124803965648908) (lf 14564237461) (lf 14564237461)) (node (lf 679987) (lf 76971988615180) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 1135001673023848492) (lf 855771895499833376) (lf 14161207443)) (node (lf 12416508055) (lf 9371909855430677545006) (lf 12416508055) (lf 12416508055)) (node (lf 122610245066907) (lf 1022435873004388378) (lf 122610245066907) (lf 122610245066907)) (node (lf 136904835801273) (lf 999900281875922958) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812127759) (lf 963882476215304199) (lf 1153040262869221412) (lf 1812127759)) (node (lf 13356277955) (lf 1144040757645852730) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 1022424879901212728) (lf 128108608413863) (lf 128108608413863)) (node (lf 3416479) (lf 792714904452071444) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3293511) (lf 855766396733718550) (lf 1597587)) (node (lf 3154468899) (lf 138546787418117) (lf 122058139467832) (lf 3154468899)) (node (lf 1062962225558880396) (lf 9298276025712291807322) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 6493974566855176880140) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 1153025968546758682) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 9371909854331165917228) (lf 140750776664134) (lf 8781442908838841073806)) (node (lf 122610110882003) (lf 1022424877082640398) (lf 122610110882003) (lf 122610110882003)) (node (lf 9224480056518695862450) (lf 1153002877996924942) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 95666437914670) (lf 972865486348484640) (lf 1253401)) (node (lf 1515577) (lf 1144009971320258606) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 124805307826208) (lf 15101321431) (lf 15101321431)) (node (lf 68727329235005) (lf 882783597659455502) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1843361) (lf 1117004866700378188) (lf 1153025969352065062) (lf 1843361)) (node (lf 56630687883331) (lf 8855419052257054507084) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738601) (lf 124809065988156) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244303) (lf 140747420958740) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3211609) (lf 882787995705966614) (lf 581639)) (node (lf 33538124849165) (lf 1117024657037197319) (lf 1044942872669356092) (lf 33538124849165)) (node (lf 62127843418185) (lf 9372063005305799114848) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958063) (lf 1153011673955860492) (lf 1958063) (lf 1958063))) (node (node (lf 9731956875) (lf 3359103) (lf 738678305993293856) (lf 9731956875)) (node (lf 11879702697) (lf 1135001672419672108) (lf 127558247841884) (lf 11879702697)) (node (lf 9076798001593970114710) (lf 124804502355988) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 6493947546356924235790) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393365) (lf 112159246352442) (lf 6789194542823244169252) (lf 12416393365)) (node (lf 4094124077) (lf 1080976068271767610) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401054597152) (lf 124805576261668) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1720444884832075838) (lf 5903633724897170210836) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 88255274378863047984037892) (lf 1080981565829988359) (lf 882802288551755824) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 9150621000632472748108) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110232232) (lf 124807723843652) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3277089) (lf 1044957169273602068) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1106053) (lf 3440993) (lf 1153049058022850582) (lf 1106053)) (node (lf 1062946280693858444) (lf 1144052852877934716) (lf 127558247841852) (lf 1062946280693858444)) (node (lf 6107586627) (lf 9372063008604333998182) (lf 6107586627) (lf 6107586627)) (node (lf 141303419314353) (lf 855760899175579660) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805715087) (lf 918828887084204039) (lf 1153018272367902752) (lf 10805715087)) (node (lf 4094107699) (lf 95664222978094) (lf 4094107699) (lf 4094107699)) (node (lf 136904298930391) (lf 1022424877619511318) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466033208) (lf 7969714093854136991758) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805797013) (lf 126450682773511) (lf 90166127984676) (lf 10805797013)) (node (lf 12819308705) (lf 1135026961187029050) (lf 12819308705) (lf 12819308705)) (node (lf 1892579) (lf 140752723427366) (lf 1892579) (lf 1892579)) (node (lf 17249067249) (lf 999887088138846228) (lf 17249067249) (lf 17249067249))) (node (node (lf 127005338443943) (lf 1080983766396960858) (lf 972874282441506864) (lf 127005338443943)) (node (lf 1044953874296258756) (lf 9298167937122211463254) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941731) (lf 16846143568) (lf 1941731) (lf 1941731)) (node (lf 3244337) (lf 6125039690877872898070) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 1153012774138593302) (lf 548899)) (node (lf 12416524455) (lf 1135030260326170720) (lf 999903583229427768) (lf 12416524455)) (node (lf 51132727140421) (lf 9371954915616207143002) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693645) (lf 1152999579327774732) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812062219) (lf 3539307) (lf 1153022670011826202) (lf 1812062219)) (node (lf 97318524477583) (lf 7896125292435443646508) (lf 122058944675908) (lf 97318524477583)) (node (lf 118761350267028) (lf 1044959917515800588) (lf 118761350267028) (lf 118761350267028)) (node (lf 2007267) (lf 972854491500707852) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 95666437570606) (lf 8560145022098342395936) (lf 1220629)) (node (lf 12819259543) (lf 9150566940944269787182) (lf 12819259543) (lf 12819259543)) (node (lf 1126021967331803290) (lf 140754333941786) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9187586568371679461560) (lf 78070694772750) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1288047087359016974) (lf 1008918475643289676) (lf 140752387866660) (lf 1288047087359016974)) (node (lf 8338874188302428700867) (lf 1135043453861691450) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 124806918537272) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211529) (lf 7010591491709087449108) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3211601) (lf 972859988790181910) (lf 106501)) (node (lf 3959775243) (lf 139647037456484) (lf 140752388030520) (lf 3959775243)) (node (lf 14966939791) (lf 1080987063388242016) (lf 14966939791) (lf 14966939791)) (node (lf 8523735143) (lf 7969714092754625363980) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731940491) (lf 3449251) (lf 140747823775770) (lf 9731940491)) (node (lf 1450033) (lf 8855419034664868462636) (lf 1044953867785797712) (lf 1450033)) (node (lf 122610110881943) (lf 124804099964942) (lf 122610110881943) (lf 122610110881943)) (node (lf 991349) (lf 6493929531958414721038) (lf 991349) (lf 991349))) (node (node (lf 5972893719) (lf 1080959575597105159) (lf 140748226428960) (lf 5972893719)) (node (lf 1515689) (lf 9371981913024715604014) (lf 1515689) (lf 1515689)) (node (lf 140202699612375) (lf 1044923081460310048) (lf 140202699612375) (lf 140202699612375)) (node (lf 14020088513050675216444) (lf 972855590743834638) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3422871587) (lf 1135019265344110668) (lf 91265639776294) (lf 3422871587)) (node (lf 12027736550504451858438) (lf 1008918473428697164) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108807751456828358694338600) (lf 15235530812) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277077) (lf 1153025968144105492) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3342681) (lf 999907978994302998) (lf 1630343)) (node (lf 97318390292645) (lf 1144046255673950320) (lf 118753162035260) (lf 97318390292645)) (node (lf 62128917192777) (lf 1135033558256894052) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 792710504258076684) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1187857) (lf 3473791) (lf 999890387479085088) (lf 1187857)) (node (lf 132503030833321) (lf 9298194935630231552044) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526426882073) (lf 124804502618132) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130775) (lf 7305604285601620901902) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139161) (lf 117656804573242) (lf 999895885305741348) (lf 14564139161)) (node (lf 1423205656064114732) (lf 981902372551442490) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 141302345490593) (lf 1044959919126413348) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358887647) (lf 675621313334919188) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 94569275629700) (lf 1117010364392734806) (lf 96763197751344) (lf 94569275629700)) (node (lf 5436416069) (lf 9298239989218691383372) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 140754334285892) (lf 909421) (lf 909421)) (node (lf 3162407) (lf 6493947550754970746902) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3391845) (lf 7305631313796454940698) (lf 1646727)) (node (lf 26941189349391) (lf 783720899873718316) (lf 1153030369009254462) (lf 26941189349391)) (node (lf 1794259) (lf 9372081028500401651824) (lf 1794259) (lf 1794259)) (node (lf 1153054011731837104) (lf 122055186415628) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879587985) (lf 1008900883591462956) (lf 828750297735561248) (lf 11879587985)) (node (lf 4094107669) (lf 1135002771930955822) (lf 4094107669) (lf 4094107669)) (node (lf 16711950553) (lf 124804636835862) (lf 16711950553) (lf 16711950553)) (node (lf 141303956299961) (lf 1153009475066789902) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 87971266199692) (lf 131950455947322) (lf 855774094523088932) (lf 87971266199692)) (node (lf 17248542881) (lf 1080987063388209210) (lf 17248542881) (lf 17248542881)) (node (lf 59930162274341) (lf 124806381404208) (lf 59930162274341) (lf 59930162274341)) (node (lf 17249050865) (lf 6789140490831622602772) (lf 17249050865) (lf 17249050865))) (node (node (lf 15503515811) (lf 1135026961187028997) (lf 140749300170800) (lf 15503515811)) (node (lf 6107521091) (lf 1144031961552814166) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 124809066020952) (lf 1958115) (lf 1958115)) (node (lf 3424565) (lf 7010483406417541988374) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 792716003963699222) (lf 1335429)) (node (lf 15637749925) (lf 1144037459715145824) (lf 882806688208945208) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 1135026961187111002) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 1153002877862707212) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 3441009) (lf 122056125939738) (lf 13624254603)) (node (lf 131403519221903) (lf 8855355984270085161004) (lf 140750642446404) (lf 131403519221903)) (node (lf 134154915709076) (lf 1022399588314824718) (lf 134154915709076) (lf 134154915709076)) (node (lf 2023651) (lf 1044912086343974924) (lf 2023651) (lf 2023651))) (node (node (lf 1253525) (lf 963865986695086126) (lf 882793494069411872) (lf 1253525)) (node (lf 16577454231) (lf 8855446057362144362542) (lf 16577454231) (lf 16577454231)) (node (lf 68725987057755) (lf 1022408385615937568) (lf 68725987057755) (lf 68725987057755)) (node (lf 1040507) (lf 1044913185855340558) (lf 1040507) (lf 1040507))) (node (node (lf 1318945) (lf 112156897542151) (lf 1153018272770555942) (lf 1318945)) (node (lf 11953940559313576148996) (lf 8265105227498765598796) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 104460248924220) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326217) (lf 8560117993903508357140) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3342673) (lf 140747555176470) (lf 1155205)) (node (lf 11745452195) (lf 1117019160351539302) (lf 104458973855804) (lf 11745452195)) (node (lf 16040845455) (lf 8855473106447699329120) (lf 16040845455) (lf 16040845455)) (node (lf 17114734831) (lf 738667308729532428) (lf 17114734831) (lf 17114734831))) (node (node (lf 11611021453) (lf 3219847) (lf 140747823874074) (lf 11611021453)) (node (lf 62125695672337) (lf 1008900881242652716) (lf 17180622928) (lf 62125695672337)) (node (lf 122609976631447) (lf 140754333843470) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980582645) (lf 7305586271203111387150) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825475609) (lf 1116988374160179246) (lf 122056528855072) (lf 3825475609)) (node (lf 16711622825) (lf 9298276001523035996206) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 1022408385884373028) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975724) (lf 972855591012335630) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11476983971) (lf 981902375571374166) (lf 122056931508262) (lf 11476983971)) (node (lf 15503794375) (lf 9298167931624653324364) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404873) (lf 17180680252) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211543) (lf 999907978860085268) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204805) (lf 3473755) (lf 140747555340310) (lf 204805)) (node (lf 130304007577765) (lf 1135043454465704056) (lf 17180524604) (lf 130304007577765)) (node (lf 12396716465226405969936) (lf 1144046255204073572) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510795824) (lf 792710506405560332) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957263) (lf 112159246352389) (lf 792721499374354464) (lf 5435957263)) (node (lf 16174686377) (lf 9372026947921477763116) (lf 16174686377) (lf 16174686377)) (node (lf 12691792317210438467608) (lf 140754333892628) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089207) (lf 8559982882616152113166) (lf 2089207) (lf 2089207))) (node (node (lf 6107127827) (lf 119855827861562) (lf 828752496758816804) (lf 6107127827)) (node (lf 8523341883) (lf 1117010363385823290) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564909216) (lf 1022418281623388198) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445881521099733975230) (lf 1153003977911222292) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10846892702916925472774) (lf 1144031962157006934) (lf 855780691592855600) (lf 10846892702916925472774)) (node (lf 7047094345) (lf 9372081008709192351820) (lf 7047094345) (lf 7047094345)) (node (lf 1007727) (lf 138001997594694) (lf 1007727) (lf 1007727)) (node (lf 3326247) (lf 7305604289999667413014) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646725) (lf 3539301) (lf 999887088541499418) (lf 1646725)) (node (lf 61027123601455) (lf 9297942734051098345516) (lf 1044939574134571070) (lf 61027123601455)) (node (lf 14430134467) (lf 1022399588180606988) (lf 14430134467) (lf 14430134467)) (node (lf 958563) (lf 999903580276637708) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 1035922479140667399) (lf 855771894291857440) (lf 1812111379)) (node (lf 11363716799950966112276) (lf 8265060175009817395246) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 136904298930377) (lf 140754333909014) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956283609) (lf 6789194530728616263694) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10335977612) (lf 138546787074055) (lf 882795692287361060) (lf 10335977612)) (node (lf 17248428193) (lf 126450683117626) (lf 17248428193) (lf 17248428193)) (node (lf 1892455) (lf 124806381568048) (lf 1892455) (lf 1892455)) (node (lf 17249018081) (lf 738671708923527188) (lf 17249018081) (lf 17249018081))) (node (node (lf 2751782949) (lf 1144034160575987717) (lf 122057602596912) (lf 2751782949)) (node (lf 13758980235) (lf 9371981935014948159574) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 140752723837016) (lf 1859787) (lf 1859787)) (node (lf 3277113) (lf 7969714098252183502870) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 6789140491931134230550) (lf 90119)) (node (lf 3825541157) (lf 123154362826848) (lf 855785088431390776) (lf 3825541157)) (node (lf 14698504331) (lf 9372062999808240975958) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 17181728860) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646745) (lf 3211625) (lf 1153012774407028762) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 1008900880973905964) (lf 1153040264614051902) (lf 91277957943850287122169870)) (node (lf 14564352149) (lf 76972458213388) (lf 14564352149) (lf 14564352149)) (node (lf 974899) (lf 1153029266142167052) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 1116987274514333740) (lf 122056528592928) (lf 14161191059)) (node (lf 12819308711) (lf 8265105211006091182126) (lf 12819308711) (lf 12819308711)) (node (lf 12765696388745191309338) (lf 84669039607834) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141303956185305) (lf 999895883829346318) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214780943) (lf 139647037456442) (lf 999907979933827108) (lf 2214780943)) (node (lf 1153025970560958624) (lf 1080990361923141690) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 131407277777095) (lf 140754334122032) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227907) (lf 6789194534027151147028) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3211591) (lf 999900282412793878) (lf 1335435)) (node (lf 1400875) (lf 131950455947364) (lf 1044936275599687736) (lf 1400875)) (node (lf 112713499443340) (lf 9150666044325327929434) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980484269) (lf 1153003977374351372) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624369291) (lf 3391859) (lf 855768597770256410) (lf 13624369291)) (node (lf 131404458745999) (lf 963864884968865836) (lf 999917877820325958) (lf 131404458745999)) (node (lf 12618104419557713788950) (lf 1022418280012775438) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1859795) (lf 7010429358823966933006) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 1008901982968873006) (lf 999907979665391648) (lf 14429659287)) (node (lf 1107986675349635222) (lf 1080959575597547566) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1567320846489067596) (lf 124805307662368) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 2056411) (lf 999903580410855438) (lf 2056411) (lf 2056411))) (node (node (lf 15100813465) (lf 1080976068271767559) (lf 1044926379994873894) (lf 15100813465)) (node (lf 918844288368394372) (lf 9371909871923351961676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 6644432956) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293453) (lf 81370034962452) (lf 3293453) (lf 3293453)))) (node (node (node (lf 122887) (lf 3473751) (lf 8560145016600784257046) (lf 122887)) (node (lf 33538393350181) (lf 1144040758115811430) (lf 140750239547452) (lf 33538393350181)) (node (lf 130856783495310) (lf 9298240000213807661152) (lf 130856783495310) (lf 130856783495310)) (node (lf 16040911023) (lf 738667310877016076) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3473789) (lf 6789140497428692369440) (lf 3154255887)) (node (lf 11216124826914660876304) (lf 1035922479141126188) (lf 140751984623704) (lf 11216124826914660876304)) (node (lf 9076798002144061571222) (lf 1022413882368851988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 8559964868217642598414) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 1144009971319816199) (lf 1153049058693939232) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 1008918473160097850) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401323098192) (lf 124805576097828) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1720444884832141422) (lf 140747018567694) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6778298403) (lf 1035945570965700694) (lf 8560118009296671146032) (lf 6778298403)) (node (lf 15503909063) (lf 1135019264605716556) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803241) (lf 1044959920871243838) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178785) (lf 1153040261795479572) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598041) (lf 3318163) (lf 140747555438614) (lf 598041)) (node (lf 8707655931444491223180) (lf 1144052852273938437) (lf 14898921532) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 9298240003512342544486) (lf 6107619411) (lf 6107619411)) (node (lf 141303419347177) (lf 828739303424589836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5436088337) (lf 783720902222528556) (lf 792721501521838112) (lf 5436088337)) (node (lf 417827) (lf 963865983540740142) (lf 417827) (lf 417827)) (node (lf 14564384969) (lf 82470016352278) (lf 14564384969) (lf 14564384969)) (node (lf 66527500640313) (lf 7231844330904412749838) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 9060515898) (lf 882795691481989156) (lf 14698111123)) (node (lf 17114325167) (lf 1035947767908483130) (lf 17114325167) (lf 17114325167)) (node (lf 843875) (lf 1022435873809694758) (lf 843875) (lf 843875)) (node (lf 141304358969569) (lf 720657308266528788) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11342766243) (lf 1035947769988956250) (lf 882802290162434096) (lf 11342766243)) (node (lf 14564270277) (lf 9371927891819419615318) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 124809065988176) (lf 614443) (lf 614443)) (node (lf 3359023) (lf 8559982887014198624278) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286731) (lf 3244349) (lf 1153011674626949142) (lf 286731)) (node (lf 7046897705) (lf 1080987063388209159) (lf 1044936275599523896) (lf 7046897705)) (node (lf 51132458688581) (lf 8855446081551400173658) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194637) (lf 17181925598) (lf 7584194637) (lf 7584194637))) (node (node (lf 1006739467) (lf 3391851) (lf 1153018271965249562) (lf 1006739467)) (node (lf 105015240155307) (lf 1116987273641410604) (lf 1044957172092174398) (lf 105015240155307)) (node (lf 16443449493) (lf 124803965747212) (lf 16443449493) (lf 16443449493)) (node (lf 111830139851395718072385586) (lf 122055186579468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 1144008872278605868) (lf 7969849211738563002400) (lf 12013756563)) (node (lf 16577405095) (lf 8265123225404600696878) (lf 16577405095) (lf 16577405095)) (node (lf 122610245001371) (lf 124804905271322) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445854497302812360920) (lf 8560117990604973473806) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4228079639) (lf 963882479503720524) (lf 122056797290532) (lf 4228079639)) (node (lf 13624713411) (lf 1117024657037197370) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 1022425979412856888) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 999895884231999508) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3342663) (lf 882787994900594710) (lf 1597603)) (node (lf 3959808043) (lf 138547391594596) (lf 1044936275599786040) (lf 3959808043)) (node (lf 129756131000460) (lf 9372063002007264231514) (lf 129756131000460) (lf 129756131000460)) (node (lf 7584211047) (lf 720652910220017676) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797105876965343236) (lf 3375481) (lf 999907979262738458) (lf 9887797105876965343236)) (node (lf 8781505959783715651726) (lf 8265123224305089069100) (lf 1044957172629045318) (lf 8781505959783715651726)) (node (lf 119311441748119) (lf 1022425976594284558) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 5682272792713718054926) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 95666572132398) (lf 87967104892960) (lf 1677910037)) (node (lf 8120639529) (lf 8855473078959908634670) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862871) (lf 1022435873407041568) (lf 140202833862871) (lf 140202833862871)) (node (lf 68726792364093) (lf 8560172033800502018062) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15100813465) (lf 1117004865827602439) (lf 999906880556400678) (lf 15100813465)) (node (lf 12027664485213765386246) (lf 9150566957436944203852) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66528037642313) (lf 6644531260) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178773) (lf 855765298430066708) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3227993) (lf 999906879482658838) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 1135039056419192944) (lf 140750642249788) (lf 90673421238059478307651620)) (node (lf 62128917192781) (lf 9372081019704308629600) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 747674510131773452) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 3383707) (lf 999889287967440928) (lf 11745239183)) (node (lf 11879702673) (lf 1144008871808630828) (lf 17181687900) (lf 11879702673)) (node (lf 1777753) (lf 1022424877485293588) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 693632411967373326) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877013) (lf 117653516009477) (lf 792723698397610020) (lf 14563877013)) (node (lf 8389107771) (lf 1117004865827602490) (lf 8389107771) (lf 8389107771)) (node (lf 12986944727638820388896) (lf 1022435873675477028) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 14093884496544902529086) (lf 6789077440436839301140) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 774711505958748292) (lf 1080981567373705302) (lf 891809487940714544) (lf 774711505958748292)) (node (lf 5436416071) (lf 9298194953222417596492) (lf 5436416071) (lf 5436416071)) (node (lf 1117020816129196200) (lf 124809469526084) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3293473) (lf 140752387735572) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1187975) (lf 3490145) (lf 720660606801412122) (lf 1187975)) (node (lf 1433647) (lf 783720897055146028) (lf 17181687868) (lf 1433647)) (node (lf 6107586579) (lf 9372081023002843512934) (lf 6107586579) (lf 6107586579)) (node (lf 1153054011731837160) (lf 76971183144972) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11879456911) (lf 963864884028997637) (lf 828750296393383968) (lf 11879456911)) (node (lf 3825623077) (lf 1035923578652409902) (lf 3825623077) (lf 3825623077)) (node (lf 136903762043081) (lf 1022425977131155478) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643491687329514818043960) (lf 720654011879129102) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805797005) (lf 126452897726522) (lf 122056797028388) (lf 10805797005)) (node (lf 17248542905) (lf 1144034160575987770) (lf 17248542905) (lf 17248542905)) (node (lf 1859779) (lf 140754334040102) (lf 1859779) (lf 1859779)) (node (lf 17249067233) (lf 8560009907512451268628) (lf 17249067233) (lf 17249067233))) (node (node (lf 15503532199) (lf 1117012563281772634) (lf 96763197915184) (lf 15503532199)) (node (lf 1663051) (lf 9371954913417183887446) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 127558583386192) (lf 2056429) (lf 2056429)) (node (lf 3260721) (lf 6493974572352735019030) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 6789194535126662774806) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1135030260460388448) (lf 8560145035292481929272) (lf 15637749927)) (node (lf 44535388872717) (lf 1035947767908565082) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 6051198665889813790732) (lf 7315693613) (lf 7315693613))) (node (node (lf 9597722763) (lf 3285391) (lf 855768595756974106) (lf 9597722763)) (node (lf 131403519221927) (lf 8043699245025388494892) (lf 140750642348100) (lf 131403519221927)) (node (lf 134154915823764) (lf 140752723214348) (lf 134154915823764) (lf 134154915823764)) (node (lf 2007251) (lf 8560262104693537964044) (lf 2007251) (lf 2007251))) (node (node (lf 1243006692703223812) (lf 95666571788334) (lf 1153025968949411872) (lf 1243006692703223812)) (node (lf 12013854871) (lf 9298140893534214635566) (lf 12013854871) (lf 12013854871)) (node (lf 1126020317460381850) (lf 738678306463055904) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445854497302006923448) (lf 972855590743670798) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1288063580436119574) (lf 1008918473160097799) (lf 6789194543922755797030) (lf 1288063580436119574)) (node (lf 1613893) (lf 1144050653250650170) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 138003608961080) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227913) (lf 828743700665794580) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3244369) (lf 82469546590230) (lf 172037)) (node (lf 11745468587) (lf 1080990363332509798) (lf 1153049060304551992) (lf 11745468587)) (node (lf 16040845511) (lf 1117015860944076896) (lf 16040845511) (lf 16040845511)) (node (lf 7449927727) (lf 720652912367501324) (lf 7449927727) (lf 7449927727))) (node (node (lf 11610988683) (lf 3473785) (lf 999917874867535898) (lf 11610988683)) (node (lf 62125695688749) (lf 9150566939844758159404) (lf 140751984590928) (lf 62125695688749)) (node (lf 135804250415303) (lf 138003608616974) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566565) (lf 675618013457858574) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 1080959577141149742) (lf 999917875270189088) (lf 2214797333)) (node (lf 1515673) (lf 9150666020136072118318) (lf 1515673) (lf 1515673)) (node (lf 17114587355) (lf 1044959918857977888) (lf 17114587355) (lf 17114587355)) (node (lf 14020088513050138345532) (lf 78071500242958) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11208532131) (lf 1144026464464650316) (lf 1044926379995037734) (lf 11208532131)) (node (lf 12027736550504384708614) (lf 8486511192379956658252) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807751488355205487591464) (lf 16846143548) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293461) (lf 999906879348441108) (lf 3293461) (lf 3293461)))) (node (node (node (lf 139271) (lf 3359067) (lf 82469546754070) (lf 139271)) (node (lf 97318390292621) (lf 1144046255204073479) (lf 6174670908) (lf 97318390292621)) (node (lf 62128917192721) (lf 1144040757645852772) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 7231916387398939181068) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1140973581) (lf 3506559) (lf 8560036935707285307424) (lf 1140973581)) (node (lf 11879686289) (lf 9371981911925203976236) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769417) (lf 124809469132820) (lf 66526963769417) (lf 66526963769417)) (node (lf 2040055) (lf 693632413309550606) (lf 2040055) (lf 2040055))) (node (node (lf 7969822190145161576596) (lf 119852807700485) (lf 8560081973902582349860) (lf 7969822190145161576596)) (node (lf 1564735) (lf 1008923970718318650) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 140752723410980) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358756543) (lf 7969669061156398088212) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1368103) (lf 1135024762768031830) (lf 122057602334768) (lf 1368103)) (node (lf 5973286981) (lf 9372026965513663807564) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 124807857963078) (lf 893003) (lf 893003)) (node (lf 3211559) (lf 693636810013884438) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187973) (lf 3424613) (lf 720660608143589402) (lf 1187973)) (node (lf 34637904994343) (lf 8486285994806401679404) (lf 972881979022901310) (lf 34637904994343)) (node (lf 1728707) (lf 9372081032898448162936) (lf 1728707) (lf 1728707)) (node (lf 1153054011731804336) (lf 1044912086343712780) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 792721505079378060) (lf 94566926286892) (lf 999900283083882528) (lf 792721505079378060)) (node (lf 3825508373) (lf 1144009971319914542) (lf 3825508373) (lf 3825508373)) (node (lf 15101272217) (lf 124809469149206) (lf 15101272217) (lf 15101272217)) (node (lf 136905775456473) (lf 738668408241160206) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87971266199692) (lf 136348502523962) (lf 999903581887250468) (lf 87971266199692)) (node (lf 12416589985) (lf 1117015860944044090) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280644) (lf 138000520937520) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249050849) (lf 7010501419716539875348) (lf 17249050849) (lf 17249050849))) (node (node (lf 15503581351) (lf 1135026961791287386) (lf 972874282710007856) (lf 15503581351)) (node (lf 1679563) (lf 8855473100950141190230) (lf 1679563) (lf 1679563)) (node (lf 2056431) (lf 122060287008856) (lf 2056431) (lf 2056431)) (node (lf 3473717) (lf 7231844335302459260950) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 999895884366217238) (lf 1138823)) (node (lf 12416589993) (lf 126452763508836) (lf 1153029269094957112) (lf 12416589993)) (node (lf 100344827939109294114947084) (lf 1144034160576069722) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980517101) (lf 6051207673089068548108) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403045515) (lf 3457393) (lf 1044919782925107226) (lf 10403045515)) (node (lf 105015105904807) (lf 9150503889449974857772) (lf 140752388128836) (lf 105015105904807)) (node (lf 1761367) (lf 1022401787338113038) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 140746884349964) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 963865986829303854) (lf 999906880153747488) (lf 1237015)) (node (lf 16577257623) (lf 9150593962542034059310) (lf 16577257623) (lf 16577257623)) (node (lf 68725718605901) (lf 792721501991600160) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007707) (lf 140747018305550) (lf 1007707) (lf 1007707))) (node (node (lf 6509830169) (lf 112159246549068) (lf 8560118003799113007142) (lf 6509830169)) (node (lf 11953940561512800755716) (lf 963882477154910284) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500755045) (lf 107758783856700) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178765) (lf 1153022669609173012) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3342675) (lf 855766397941694486) (lf 1220741)) (node (lf 11745452171) (lf 1117019159478976519) (lf 972881979022753852) (lf 11745452171)) (node (lf 130856783528134) (lf 9150621011627589025888) (lf 130856783528134) (lf 130856783528134)) (node (lf 1974511) (lf 7231862344203410636812) (lf 1974511) (lf 1974511))) (node (node (lf 13758505101) (lf 3375485) (lf 1044957169676255258) (lf 13758505101)) (node (lf 11215841098488869093392) (lf 8855446056262632734764) (lf 17181687888) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 1022399588717477908) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040053) (lf 675618014800035854) (lf 2040053) (lf 2040053))) (node (node (lf 5972959257) (lf 1135002772535476270) (lf 1044923081460252704) (lf 5972959257)) (node (lf 16711622809) (lf 9372062977818008420398) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800657) (lf 1022413883442593828) (lf 53332555800657) (lf 53332555800657)) (node (lf 140754468946164) (lf 8560262105793049591822) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12013854883) (lf 1008923973201428566) (lf 1044926379995136038) (lf 12013854883)) (node (lf 127008023060679) (lf 9371954907919625748556) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 17181728828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227927) (lf 8560181044298291658772) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204817) (lf 3490139) (lf 8560262110191096102934) (lf 204817)) (node (lf 130304007577741) (lf 1135043453861691399) (lf 118753430536252) (lf 130304007577741)) (node (lf 12396716473473078755344) (lf 1135043453861691492) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 13577312605488242360368) (lf 999895883695128588) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214731789) (lf 117656804573189) (lf 7010555469509138186272) (lf 2214731789)) (node (lf 16174686353) (lf 9298276000423524368428) (lf 16174686353) (lf 16174686353)) (node (lf 12691900407449987498008) (lf 1022401787874983958) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577781975) (lf 1153006176531857422) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959644171) (lf 123151745236997) (lf 828752497564123172) (lf 3959644171)) (node (lf 8523341871) (lf 1135024762163740730) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668512) (lf 91266109374502) (lf 140752589668512) (lf 140752589668512)) (node (lf 9445881521099197104318) (lf 999883789603913748) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811084653856798556166) (lf 1008926172224684122) (lf 855780692398161968) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 981902373222563926) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 138003609075782) (lf 909387) (lf 909387)) (node (lf 3375405) (lf 693636811356061718) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3359079) (lf 1153009475872096282) (lf 1253521)) (node (lf 25841409253391) (lf 9371729710346070769708) (lf 140750239694910) (lf 25841409253391)) (node (lf 14430134419) (lf 1022405085738827788) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 1153025967607234572) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 1035922481355735084) (lf 891800691847692320) (lf 1812127763)) (node (lf 11363716799950563344404) (lf 918829988206706734) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 9150593986187843141784) (lf 1022405086678351898) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 141303956283577) (lf 792711603769704462) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10738630796) (lf 138547525812282) (lf 882795693092667428) (lf 10738630796)) (node (lf 104465954111648) (lf 131948912345146) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731273252903) (lf 124806381666352) (lf 57731273252903) (lf 57731273252903)) (node (lf 17248952545) (lf 999889287162134548) (lf 17248952545) (lf 17248952545))) (node (node (lf 3288670247) (lf 1144034161046044762) (lf 1044931877553274928) (lf 3288670247)) (node (lf 1663171) (lf 9150666042126304673878) (lf 1663171) (lf 1663171)) (node (lf 1859755) (lf 140754334449752) (lf 1859755) (lf 1859755)) (node (lf 3309881) (lf 720658409925640214) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 738672806287671318) (lf 155655)) (node (lf 7046766629) (lf 1035951068523839584) (lf 101160438956088) (lf 7046766629)) (node (lf 1679437) (lf 9372081014206750490710) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 17181925468) (lf 1941613) (lf 1941613))) (node (node (lf 1646761) (lf 3309929) (lf 792718200839471130) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 94564711350316) (lf 122058542121022) (lf 91277957943850287122137102)) (node (lf 14161584277) (lf 124803965485068) (lf 14161584277) (lf 14161584277)) (node (lf 811091) (lf 891789698207891468) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 1116987273641295879) (lf 1044923081459990560) (lf 10403111059)) (node (lf 12819308695) (lf 9150548926545760272430) (lf 12819308695) (lf 12819308695)) (node (lf 104576584816600607743361050) (lf 1022424877887946778) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141303956185273) (lf 1153018271159943182) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228128791) (lf 963882476215304197) (lf 90166128148516) (lf 4228128791)) (node (lf 140749837828256) (lf 1117019159478976570) (lf 140749837828256) (lf 140749837828256)) (node (lf 131407277777063) (lf 101161714024504) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260675) (lf 792714902304587796) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3227975) (lf 8560117995003019984918) (lf 1597579)) (node (lf 3154485291) (lf 136348368306276) (lf 140749837041720) (lf 3154485291)) (node (lf 1062962225558880396) (lf 9298239996915272777818) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 999883789067042828) (lf 15906480301) (lf 15906480301))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 999903581216161818) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 9150548925446248644652) (lf 1153040265150922822) (lf 7010555477762724118670)) (node (lf 12618104419557713690646) (lf 78071969841166) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1859763) (lf 666610815545278478) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 1008901980485435399) (lf 8560181050895361425440) (lf 14429642899)) (node (lf 1107989974287171734) (lf 1116988373153382446) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123710025195735) (lf 1022424878290599968) (lf 123710025195735) (lf 123710025195735)) (node (lf 2072701) (lf 8560145012202737745934) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 1080976069815566412) (lf 140748628918310) (lf 1319057)) (node (lf 1630279) (lf 8265123241897275113548) (lf 1630279) (lf 1630279)) (node (lf 62129454227497) (lf 15234367548) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326221) (lf 122055723286548) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3490135) (lf 1153025968278323222) (lf 188423)) (node (lf 26941055082509) (lf 1144040758250029158) (lf 107757508788284) (lf 26941055082509)) (node (lf 1071978770662473870) (lf 9372026976508780085344) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2089199) (lf 999889286625263628) (lf 2089199) (lf 2089199))) (node (node (lf 3154239499) (lf 3506557) (lf 738678303845810208) (lf 3154239499)) (node (lf 11879702701) (lf 1080958476085919788) (lf 1044957173837004888) (lf 11879702701)) (node (lf 9076770979996205891734) (lf 1022418280415428628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 1153003977508569102) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877015) (lf 1144009971924451374) (lf 747687702123823140) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 112156897542202) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1585320401323098144) (lf 1022424878559035428) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 14093884496544902529086) (lf 140752387686414) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3020234789) (lf 1035945571099918422) (lf 1153022671488221232) (lf 3020234789)) (node (lf 8486466154191170060422) (lf 1144026463994675276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465800) (lf 1022425980218163268) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3211553) (lf 122055723548692) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598057) (lf 3375457) (lf 1044957169407819798) (lf 598057)) (node (lf 1062946280693907596) (lf 1144052852743716988) (lf 127550328897596) (lf 1062946280693907596)) (node (lf 5839151171) (lf 9372026979807314968678) (lf 5839151171) (lf 5839151171)) (node (lf 132507057856689) (lf 8560117989505461846028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436219409) (lf 94566925942828) (lf 999895885037305888) (lf 5436219409)) (node (lf 1466531) (lf 981880382318657582) (lf 1466531) (lf 1466531)) (node (lf 16711885015) (lf 124804636573718) (lf 16711885015) (lf 16711885015)) (node (lf 13872496543863466164312) (lf 7305631307199385174030) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14698111115) (lf 126450682773509) (lf 90165322678308) (lf 14698111115)) (node (lf 17114325167) (lf 1080983764853276730) (lf 17114325167) (lf 17114325167)) (node (lf 811075) (lf 124805710577702) (lf 811075) (lf 811075)) (node (lf 17249067257) (lf 720657309608706068) (lf 17249067257) (lf 17249067257))) (node (node (lf 127004935774371) (lf 1035947770123173978) (lf 1153029268558086192) (lf 127004935774371)) (node (lf 15638012101) (lf 8855446079352376918102) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 15234465872) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457327) (lf 1153006177068728342) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3309885) (lf 7305658333195195957270) (lf 548875)) (node (lf 11342766245) (lf 1080987064931844192) (lf 140749836877880) (lf 11342766245)) (node (lf 42336231399437) (lf 9150593986731289870426) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194605) (lf 140753059471464) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 3441003) (lf 828746997858500634) (lf 1812045835)) (node (lf 97318524510351) (lf 1135001672419328044) (lf 140752388079678) (lf 97318524510351)) (node (lf 16443285653) (lf 124809469067276) (lf 16443285653) (lf 16443285653)) (node (lf 2023669) (lf 1044912086343876620) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 1144008871808172039) (lf 855771896305139744) (lf 14161240211)) (node (lf 16577405079) (lf 981880382990008366) (lf 16577405079) (lf 16577405079)) (node (lf 1126021967331868874) (lf 138003608715290) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445854497302812360888) (lf 1153022669206519822) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4228079631) (lf 981896877879017548) (lf 1044925280483508260) (lf 4228079631)) (node (lf 13624729795) (lf 1135039055815114810) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 124806918438968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3383707) (lf 8560081965106489327636) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 891795194289553430) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 138547525812324) (lf 140749837140024) (lf 3154468875)) (node (lf 14966939847) (lf 9372081016405773746266) (lf 14966939847) (lf 14966939847)) (node (lf 8523751535) (lf 7231844329804901122060) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887797121270128132100) (lf 3408249) (lf 122056126103578) (lf 9887797121270128132100)) (node (lf 8781505959783715618958) (lf 981879283478380588) (lf 1153049061244076102) (lf 8781505959783715618958)) (node (lf 122610110881991) (lf 124804099866638) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389599349) (lf 5903633721598635327502) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797335) (lf 1035923580867362862) (lf 122056528756768) (lf 2214797335)) (node (lf 8120639513) (lf 9150620984139798331438) (lf 8120639513) (lf 8120639513)) (node (lf 17114603743) (lf 124805307924512) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050675347548) (lf 8560181040999756775438) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15100813457) (lf 1117004866834595916) (lf 999907980068044838) (lf 15100813457)) (node (lf 12027736542807803314182) (lf 9298140910026889052236) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642281) (lf 15234465852) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195157) (lf 999903580813508628) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3277145) (lf 891795194960723990) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 1135039056553410672) (lf 1044943972181000252) (lf 90673421238059478307651596)) (node (lf 53331750395921) (lf 1080990361923141732) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913457) (lf 8560036924712169029644) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745222795) (lf 3408255) (lf 8560027928508030550048) (lf 11745222795)) (node (lf 16174686383) (lf 8855473077860397006892) (lf 140753059430504) (lf 16174686383)) (node (lf 53332287348809) (lf 1022425976996937748) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114800375) (lf 7010456380421731205134) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416458905) (lf 117656670355514) (lf 7010555471708161441828) (lf 12416458905)) (node (lf 68723570860077) (lf 1135019264605519930) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345490649) (lf 124805576359972) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358953183) (lf 675621311992741908) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 92370051022980) (lf 1117010364258517078) (lf 96762392444976) (lf 92370051022980)) (node (lf 5973286983) (lf 9371981929517390020684) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579047833768) (lf 1044959921273897028) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326241) (lf 1153049057888632852) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1253511) (lf 3514795) (lf 7010483408616565243930) (lf 1253511)) (node (lf 26941189349415) (lf 8043564137036567134252) (lf 140753058463804) (lf 26941189349415)) (node (lf 12470404365078690807826) (lf 9298276037806919712880) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9445818464107210014896) (lf 972854491232043020) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805715085) (lf 963864887183458348) (lf 7010591498306157215776) (lf 10805715085)) (node (lf 4094058517) (lf 1080959575597203502) (lf 4094058517) (lf 4094058517)) (node (lf 136903762043033) (lf 124804636737558) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956300009) (lf 999887087736193038) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10403094669) (lf 131950321729594) (lf 1044925280483246116) (lf 10403094669)) (node (lf 12819243169) (lf 123152013983802) (lf 12819243169) (lf 12819243169)) (node (lf 1859747) (lf 1022418282294476848) (lf 1859747) (lf 1859747)) (node (lf 17249050873) (lf 1153009475469443092) (lf 17249050873) (lf 17249050873))) (node (node (lf 11745419427) (lf 1117012562409111559) (lf 122057602498608) (lf 11745419427)) (node (lf 5167996995) (lf 1117010363385938006) (lf 5167996995) (lf 5167996995)) (node (lf 1941707) (lf 17181728848) (lf 1941707) (lf 1941707)) (node (lf 3309873) (lf 6789122477532624715798) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 792716001816215574) (lf 1138821)) (node (lf 11879653541) (lf 1144037459580928096) (lf 1153025970560024632) (lf 11879653541)) (node (lf 51132727140365) (lf 1080983764853358682) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501005) (lf 6493920523659648335884) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403029131) (lf 3375473) (lf 84667764539418) (lf 10403029131)) (node (lf 105015240155279) (lf 8265060173910305767468) (lf 1153040265016705092) (lf 105015240155279)) (node (lf 1098997070428668052) (lf 140754333827084) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007219) (lf 1153040261258608652) (lf 2007219) (lf 2007219))) (node (node (lf 10268876947) (lf 918829990421299246) (lf 7305793446681575456800) (lf 10268876947)) (node (lf 12819161239) (lf 9371927869829187059758) (lf 12819161239) (lf 12819161239)) (node (lf 9224371956382669815962) (lf 1022407286104293408) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854496202495295672) (lf 78071500079118) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1288063580436119566) (lf 1008918475777507404) (lf 792724797909237798) (lf 1288063580436119566)) (node (lf 55530505183301) (lf 1144052852273938490) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 1044959920468590648) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260681) (lf 828743701471100948) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3260753) (lf 122055857504278) (lf 303109)) (node (lf 11611234467) (lf 1080990361923141639) (lf 882809985133166652) (lf 11611234467)) (node (lf 14966907023) (lf 1135030259721994336) (lf 14966907023) (lf 14966907023)) (node (lf 8523735087) (lf 8560009903114404757516) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758472331) (lf 3506553) (lf 1153040262198132762) (lf 13758472331)) (node (lf 62125695688745) (lf 9298140892434703007788) (lf 14898921552) (lf 62125695688745)) (node (lf 119311441649815) (lf 1044959917650018318) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024117) (lf 7010438366023221690382) (lf 1024117) (lf 1024117))) (node (node (lf 3825410069) (lf 1116988374025961518) (lf 8560262115688654241824) (lf 3825410069)) (node (lf 2039993) (lf 9298239972726016966702) (lf 2039993) (lf 2039993)) (node (lf 17114587351) (lf 140752723378208) (lf 17114587351) (lf 17114587351)) (node (lf 114852565098911132447113276) (lf 1044913185855504398) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11476967587) (lf 1144026464598868044) (lf 140748629082150) (lf 11476967587)) (node (lf 13490512067) (lf 8855446073854818779212) (lf 13490512067) (lf 13490512067)) (node (lf 108807751488355205353373736) (lf 127550328954940) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326229) (lf 8560172037099036901396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204807) (lf 3391835) (lf 122055857668118) (lf 204807)) (node (lf 95119232770189) (lf 1144046255808168048) (lf 14898823228) (lf 95119232770189)) (node (lf 12396716473473078755400) (lf 1117024657037197412) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577312605488510992464) (lf 792710505600253964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214731791) (lf 3539327) (lf 1153012774809681952) (lf 2214731791)) (node (lf 16174686381) (lf 9150666019036560490540) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769369) (lf 1044959918052671508) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783975) (lf 693632414114856974) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 119855693643834) (lf 1153018272636338212) (lf 1269787)) (node (lf 4228341807) (lf 1035945568885194810) (lf 4228341807) (lf 4228341807)) (node (lf 140752589668568) (lf 140754334023716) (lf 140752589668568) (lf 140752589668568)) (node (lf 9445881521099734106334) (lf 999881590580625428) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 56628003282983) (lf 1135024762902249558) (lf 1044931877553012784) (lf 56628003282983)) (node (lf 7047028805) (lf 9298276018015710412876) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 1022435875957178438) (lf 892971) (lf 892971)) (node (lf 3260711) (lf 7010456384819777716246) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253509) (lf 3457381) (lf 7969714100451206758426) (lf 1253509)) (node (lf 26941189316623) (lf 8855220876281263800364) (lf 104459779309630) (lf 26941189316623)) (node (lf 1728659) (lf 16845135932) (lf 1728659) (lf 1728659)) (node (lf 1153054011597586608) (lf 140746884087820) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1204243) (lf 94567060504620) (lf 8560118000500578123808) (lf 1204243)) (node (lf 4093943829) (lf 7896125293534955274286) (lf 4093943829) (lf 4093943829)) (node (lf 16711885001) (lf 138003608682518) (lf 16711885001) (lf 16711885001)) (node (lf 136905775325369) (lf 1153011674090078222) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10738679956) (lf 138546787074053) (lf 8560145024297365651492) (lf 10738679956)) (node (lf 17248493745) (lf 1135030259721961530) (lf 17248493745) (lf 17248493745)) (node (lf 107598678076773038304280612) (lf 1022424879364341808) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141303956250849) (lf 7231862348601457147924) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 8486285992611741450374) (lf 1135026961187028999) (lf 8560262124484747264048) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 9150621006130030886998) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 138003609223256) (lf 1958091) (lf 1958091)) (node (lf 3211577) (lf 7305631311597431685142) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1153018271696814102) (lf 1204359)) (node (lf 15637815465) (lf 126452897726564) (lf 999907981276004408) (lf 15637815465)) (node (lf 112713566560397) (lf 8855473103149164445786) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 7231799293808627335180) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476787339) (lf 3482023) (lf 140747823611930) (lf 11476787339)) (node (lf 96218744414351) (lf 9298077842039919706156) (lf 1153049061109858372) (lf 96218744414351)) (node (lf 48934106587207) (lf 720654012348891150) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023603) (lf 140752387670028) (lf 2023603) (lf 2023603))) (node (node (lf 5838675991) (lf 981880385204600878) (lf 8560172043696106668064) (lf 5838675991)) (node (lf 855785096216887446) (lf 9298167915131978907694) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 68725987057741) (lf 1022413883174158368) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007675) (lf 855761999895183374) (lf 1007675) (lf 1007675))) (node (node (lf 6509830161) (lf 1035940073407561804) (lf 1153022670817132582) (lf 6509830161)) (node (lf 13490495683) (lf 8855401037858544992332) (lf 13490495683) (lf 13490495683)) (node (lf 57731273498697) (lf 124807723647036) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195149) (lf 855765297222090772) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3359063) (lf 7969849206241004863510) (lf 1351813)) (node (lf 783720904639398026) (lf 1117019160485757030) (lf 104459779162172) (lf 783720904639398026)) (node (lf 122059348295822) (lf 9298194964217533874272) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194287) (lf 7305649320498383061004) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758734477) (lf 3391869) (lf 140752387784730) (lf 13758734477)) (node (lf 91882494582086001678942224) (lf 9150593961442522431532) (lf 140753058463824) (lf 91882494582086001678942224)) (node (lf 135804653068439) (lf 1022401787740766228) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072821) (lf 7969669057857863204878) (lf 2072821) (lf 2072821))) (node (node (lf 5973155865) (lf 1135002772669693998) (lf 140748226527264) (lf 5973155865)) (node (lf 34638710399003) (lf 9372080992216517935150) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555800609) (lf 1022418281489170468) (lf 53332555800609) (lf 53332555800609)) (node (lf 140754468946156) (lf 1153040261392826382) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12013887651) (lf 1008923973335646294) (lf 140752387883046) (lf 12013887651)) (node (lf 14430036163) (lf 1035940071327170636) (lf 14430036163) (lf 14430036163)) (node (lf 136904835915977) (lf 17181925436) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277079) (lf 1153030366190682132) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335889) (lf 3539291) (lf 1153040261929697302) (lf 335889)) (node (lf 130303739076749) (lf 1135043454599921784) (lf 122060286918716) (lf 130303739076749)) (node (lf 12396716473473078722576) (lf 1144050653250650212) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312604388730732592) (lf 1153018271025725452) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288473613) (lf 139647037456389) (lf 7231916398394055458848) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 9372062976718496792620) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12691900403601495359512) (lf 1022405086409916438) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023655) (lf 6493974567954688507918) (lf 2023655) (lf 2023655))) (node (node (lf 6107127819) (lf 123151745236999) (lf 8560118002699601379364) (lf 6107127819)) (node (lf 1432213954964701230) (lf 1144031961552699450) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1153045214564909216) (lf 124805710315558) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9408965512754617893054) (lf 6051252713483388846100) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144904496058220550) (lf 1008926172358901850) (lf 999903582692556848) (lf 10847144904496058220550)) (node (lf 13490512069) (lf 8855419057754612645974) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 1044959921408114758) (lf 909355) (lf 909355)) (node (lf 3440941) (lf 7969687076654419230742) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384593) (lf 3408231) (lf 999889287564787738) (lf 1384593)) (node (lf 34637770711055) (lf 918828887084318764) (lf 972881979291402302) (lf 34637770711055)) (node (lf 14698569923) (lf 1022407284762116108) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 882782498147827724) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 1080958477495304236) (lf 87966299422752) (lf 10134659219)) (node (lf 12819308723) (lf 9298077843139431333934) (lf 12819308723) (lf 12819308723)) (node (lf 1794139) (lf 1022407285701640218) (lf 1794139) (lf 1794139)) (node (lf 136905641238745) (lf 7010555459613533536270) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2214813719) (lf 139646432919557) (lf 999906880422182948) (lf 2214813719)) (node (lf 140750240546992) (lf 136347495727162) (lf 140750240546992) (lf 140750240546992)) (node (lf 108203214782563847118798918) (lf 138003608895536) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 9482770506747171700960) (lf 8560027921910960783380) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 3825541159) (lf 1144034160575987719) (lf 140749300269104) (lf 3825541159)) (node (lf 1794251) (lf 9298239994716249522262) (lf 1794251) (lf 1794251)) (node (lf 2056395) (lf 15235530844) (lf 2056395) (lf 2056395)) (node (lf 3359035) (lf 999887088273063958) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p38851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb3c67d80471b3204ec0fb8d6d03fe4cfaa01cdf10d221a649f28d3901ca1b8c6fe83d9027a150c22f8835109b22ac42684e085230a440fb53e5a7ce4f9438847b991721ee29f2c14f27c9229646088a50d1950061a6896c8f2f1e5c03453ff90961ebe45d87aea64714745de479f8f3e4c8c16253fd869a2a129fdc34d15214fe69f48792a7ef213445593f58f9206829f9c51d0a36265a3f5c7f90fd50416082879ea7e31ae4453c8b3114e1a329f7c8ab10991ea645c87a8a7db1b243198441074e1d349b2857ea7d717fc2fa93e2a7d322ec3cf53e782a24f960798088a7c701349f0c05308814f7e3488699066e1c3a9eec5f527b7170c33653d989f21c429ebc9e313c202229eaca03140a02223cbc797022a22543d9533d80d24cf442753cfa79e1e529e9c3d9027a150c270846127a321349e7c8ab10694f365188a3301114f2e0a98088a7930b7416d8088a78f08a41a78344a78b18fc15652d38e424b4a9e1c345277e142224dc3290642041c0a281288927124c34a849aa7834e8c28a8605090211fc11c8237005d4efe404881510bd4ef639186d70c821d62983c549260e21529a5c7212695210e4598842a777205440453b9858e0ab2441c89f11054ede1e2858e9197232c3ff87478e361d1c3428340a76b1c6c1ad8748a7671b2c3a253b1a61a22f29d7c65905660aa29d6c4650a054eae2328500a7531c7c0b08504a74f230443453a58d9218cc3a253a38bf61a9428a53a187fe18129b1c86d26c51cee30e87730e751d2e1ae86370e3621b43a5539f87ea108a9cec3e701114bae1fc92eaa7374cf403447f991561fe2428c8510ffb21943fe539988ca12929cbc4e30ab54e562c585cca72718bc3a253918c7e19ca448c8910bcd4e3e31d8756a6f718841ff937aa71b18fc154478b8f1622fa9abc71d07e2185c9ab478f8f1e22f4398538b8d2e1aa424a53898c4e02fc1335387919a21529b1c71d0a0a140c2ee9362a70b1c6c3a55383878a4b429c0c6bf0e7921b638c88cb119e1e3c3c588bd10ae4e023c6c78d10d94e0628285030baa19f4397537f8d7e12529bec32b05660df29b8c61926e21d12264c47508ee00ba261c4c90d3a130a9bdc63d0c094de620083fd005d4dde38d872f26a24dd638d86c90c661d1a2c1c5650b054dce2b58643078a1b742cb5371a6a21cd29b7c56b0ade07da9b6d2db0e89222e3c7888b0bcd21763c6885ca6d7230442b536987f60fdc0175305a60a215a9b3c59b0b014d9644088d0a6c71a0c3a253618ada15bc017482f913e20ba39fc6230e7d4d7e32c935d917e230444c535ba5aa225a9acc3f10e364d5e467878b10ae232c3c788bd0a3a1cbc33e8500a6ab18bc9a9c71b0e8d4d469a388ca910322cc440534f844e0ad4140488d911a179a9a1c74d26860a029a6c2d704c51d1638d8744a6971afc39c534990aa4d1e46688bc8fcf227c3f353458e3608b41ac82890e9a4d0e3f3889f11a54d0636a83370e254cfe19880690ff64cf644a8796a6770ba4355810b0645161e0288587052a07da99cc0410136107c0605337807e083c0da81ce820b22ec3e34103820a040c35553358dc204a2968c6df25a112ae25584b10d55052e01e814b011116362b5858d0c094cce0288235046e07da998c211041e098a88bd117224e0f2c88f511787a20f5c88b429d853a06ec11f532f885e4cbc1e3838b08454cbe1ef8422a65b054c1f49328a657190c1fa8604a65301441098088a64f05bc7b2532587f21812991c8bb0fd14c8602983e301114c7e8a2865522654c761b6836921d54c6e1b6837721b94c661b5837506f247823e8c8bb0fa14c5e1b58375239146ae1b5837923554c5603483ad0f22208e45c8822a6271c8c367930ea6231c643ff88070f1e1e3445e885d0a06141433e85d50e6d4c3e32483650eb10cf619d833d01114bee23987250a524bea986c8cd0ffd0796173833303ca0c82985c1e905960aba984d2e50a894c1e4668866a60b1e2c4675303a46e39ac20a923aa603189413352ed8ac61ae430a92eca5cf1c941fc851497eb4b9c6318c6717ea313c63252ff82c20d22972d2d510cd313e35d87210ede1cf25fac71b170a2fd43c788bd25ca1ad462752e5869a4b9297ec72508f214c497dc3ff0a1d2fd61ad871b0ffe232c3a4874b0d0a1b2c2ef8bf50692055c0b08c1f25f31c9423c853107fe145a979c6b70c320d4439852e5a5ca1cc2974c71b25f1200638d92f30f1e22f497488010f16233c97cc7490e9619e42e98730a5d30d0c33f92e8a5ef233c97ac8c110014bce38d87ff11960d0c3428748a5e30b8c1a047418e421d02973d2e717094bbe2b192ed839215e2975c4730a294b9e63392e718ca1c8435f87410c4a4b7c56752e798ce1b0c38d86af25ce146c28f8c1f17921c941fc84730a2a055c5c2835b0e92232c467878f0f1622f4400834d25d30d142eb8730a5cf319c361871b25ce22f43c788cb0e920d6c5c252e78d5e319c38d872f25cb184462752e38e36215442b878f0f1622f4467872f0ba61d12970c161045a140c3458348a5bf1b0c38d822905c60d2c1ad834110021e2c4678748a5bb1c6c31b82270e8e4b6e2f388cf111b230444652d98d5e185c39852d78e3a05841a252d5919a232a969c6bf0e814b462b5864503ea165a2e4c6db0ebd171e2e380870b91) (ReplayFast.packedGroup 6 0x225638f93c691271c749d548918c624d3a447c16d264d21f61bc931a90e70dac98e43458e3e0d122bac5630ae915fe2b2857e839700dc0e5439980720e621cdc039073502be01980ae815700cc05540ad806602b2058c0330161048e02381228193011406441dd809207720efc04903bd076e02481da83c301240f0439d80720e7208ac03502290ebe02583ae8763012c1d843ad80960eb21dac04b07690ece02583b28e931c6c3a445818aca1602437c8c110e51e6e466879a907f233443e4837919a20fa3e0c8cd0f811e1e44a8786903b225440e47d7912a1f5a3d1c8950f451fb644a87ec9053225441b4827912a20a23c2c8ab0f09206e455881a8f7b22ac3de47b191561ec240ac8ab104d1f8e40a87e2908f21bc423483190de20c23e1c86f0f85222644f8890910f227c44e4875916622c23f9c8b30fe5204e459887488df204c237482190262082432c8131111214e40988529077204c41d482d902620b2430c865110d203e432880e8fdf21943f747d990ca1f623c1c8bb0f0520f645d8860903322ec40c480b9176202a3c0c8b90f011f4e45c87d28d1b22a4346479b91461a322f3c8930bcd1e6644785e688df20f423740698f3601a23c9c79900d11e463c980688f131e4403440158f1200523c3c78700291e163c280148f071e0c00a48099012205446b9352a6cf18b42b2936690af0d6c0b083430d161c6c1a285e50d0a177c9a988cf1182215c28443418e3e0d021a4c71f06910d0e38f8342868f1c7c1a3472f8e321cba39bc7190e6d1cd638c8734a5b31c6496c530b86c24c2a282c71d0a09142638e85088a031c7428045038e3a140a283c71d0a0d15de2b185768af3158c2bc54498c425122a17c723285d50463919410a81f15aca0754658c3e451aa0dc61f28351cee390873aa71f1c8c9c75335809e4cd22c3c2110b0d4e0639093808e7f1c8439f429d81460a72987c723261d07de02881f6878f014c1e3475b8e461d6a3acc7230eb11d76391875c8eaf1c8c3ab475f8e461d7a2e4c7230b91144e39285128a231c9428845178e4a145a287c7250a1d145639285148e7b1c8439e41c18ade07021c9c56d0725165e2b585968253013c09440d1809a0342060c03b018116562b585948b2715ac2c945918ad616422c7c56b0b1d073601f81cc83a700fc0e941cf807e073a0e8c03f03a10e9602083a4a5e71c6497947398e421ce2a27c719289d4bae39292eaa0e300fc83854258c4250929d1c72527454dbe028936ea6271d9c989546384920914725546186ba1d323c0c7810029517e35e870e8143034404f80a10c09421684290d703023be2a2ecf490302430223ec47b08fa00baa2dd10924b6150c93154598bfa17ec0539360a8af05f40bb8097018151563198580a8a71a4c34d870ca8a3013402882aaa81b15ac0fa940ca89f1c7438f8b6aa89b18540e4824ca76f1b4c31e856b0b724eda261c05309851d3631a86c90e99512e2b1856518a54f6635e93d8a8930b648a354478d921b2c5fc54458da61af427387108e2f18dc3198b308e2b1c543478716a887051c0a28710a88318f4a1fc3f5088550f635e84730d550ce636a85c506721c3a866d0cd1ed60bd487a507180e200840e74ff5809e01441944ee59dca3fd40c59070a87741e47fe818b1dd950e635e84f70e194f6e31e93daa853202440a94288f1f1c643c75437a5aa21c2a16c22d274f0d64a1b48bfa74e22fa00dc01b285a00ec01f942b069a0d4447354378c6e232e38c88caa86b04dc99f541d807a0104a0e542d866e50b2a19c6b50c221cc638c8730a86315aca06542f8d9e50423fac7f50fc3227c3f0542d807a00fca11d1711f560bd4907541d89e6124aa0dc03b008210b2399c7190e654bc611692f0a81b16e4368940ea68f07541598280a46f07248b851478c7a19ca465c731268e232a77ad2430ae248da3ffc03d007605f23c7c78f0ffd006ea0685b914821664516801b0c7e509448582cf2626299c0e486330d921c6c30a85630d7215dc43888cd0ffe21f41b0858103aa0aa4112897905c60d2c1ad83408037508c19b86d5127a01e4035940d0b72006c0fb941d0b3228b42b186b91dea0c8417089790e3e08b4a0d890b0c2a0d2c2bb8871119a1ffc1ab83409deb24f403a803b002e01ac01f836f12f209ac068890b0696451c8a682771de950ae16b826aa853235c9ba5423a8460b3c1b08382a84f0be443bc877113e1fd2a12c03b007e0b2411a8264a84724f4a0e8a2d281a166419b83870d72158c15982d712161854113857710ea22cc3ef824d28430d2c4bc541f90ea22cc3ef541d945a0724485941b85ae00fc01d826aa83317e433953f987b24fe23f2c8cd0fc9505e0e48d44a82b07ec6b453f9a7f201a2a09c06927f202c2a08c63b0eb1503e31c8590a81b18f4336540b807a010424c540988e6126242ac855119a219c2a254078c7e0b3c3375403866e1b5438753eb8a324ea29f2c4e709814f7e44f88769ba7374c01e80410d421a4424c53dd8c6615fa3cac8ab0f2a01a222fc45f279f4f3c0344dd38d221a649ee93df0b8a17d433993eb27ca16e432686e31be234e407294030e16366409d82dd011213bc0a3814d19f6336c02380351ba6378c1e682d703a6355c102933ea80b21d445988c29ba7336c01a80e5078e00b41c58dd307a6)) (q (ReplayFast.packedGroup 6 0x1bd435555fba6560f1aafcc10b02121aaaafbc0db015a1e8440a83acabeb08ec0f895f38c8a0aa2adcc02501d607bc06845898b121e22216c1472b71109621685ef0849574e1e58389022a574c1cc55f181ca20d422c55ef800a02b2af6c57d03bd16263e981db04da034225ac589096a0f1aaf5c0dd0066011c07c8796a7ef17c4301842880bf019c031805f27ee136aaf4c70b07d21732af3c3e70c3e0e92af2c61f2b9111161c48398887f10fc22250538096011c82955e38c821d7aaf0c3992bbf20843d355dd810613f2aedc07d09f951ee1fc947aabb3191ca1f55d78d1e1a7424a55d58bd217dc21455d390421edaae8c15109f9573e32a92cea6bf182c9af55cd87a21e52ae5c6df0c8a07d42c843278bde180c131431f864e1a7c18f55c984420fa438585d0ab8f13f435e86d10d55571624184890d55570e1fa8428ab3703a4acd55c1821a1aaaadfc0f9022956f60dc81ceab7700a40e755b9896e04a2adbc30f06061aaaadac3150d5556ce3d080aaab6355d408a55af81f60452ad6c7af02291d1e96a930d0e8d56ae353869b064956a69a995a7a5ee0d02ad2c217039d4d7e9af872eab4708640e655a18daa0c82a87c51b2a1d567e2bd85cca73b01049ce559da73601a43df882d024600441d6445f87b2150c072845eab370254060559987ea533aacbc8750dd1128e36384d10945565635886c30dd222d445693df25aa15d42e99352ab271c7438d8c2cab231e6c456558fa80a15d2ac6c6850681562e06c80d721c1117607280db1dbd115e22b806108b956261ec8dec88b707ec22d45b78f2621842db5587a1ca47d42a191eca6e30f7c9b8558590ea2342ac1c2590399560666b82f71aa555fe9c292e50a9155f632181f30b2d55ee96a9546aabb1adcaae55798c6e4d4a771c18b1dc555de3578732aaeb1e8c3d9556fa73655baab9cc3303922af2ab8c6c30e9155be42784deaadb1b2c3a4556b83ea0ca2ab4c6170e69559e0838128aacb1a0c2ee8500aac723544639561a70a1d242e986790e5d557e11692d6aabb1b0ca8f554b90be21749dd88d52a95556e3128738a5ff18dc97f55598c861b741e2858eaaaf0fa42e8555583921ae42bb55538bca0d22aa8c8cf25ea22e2aa7c35d0e9155360b0954b86b64e143a485df0d0a0d22aa3c35d2a8d55261a688a8aa8f18dc9c255258daa5492aa2c6b3114d550e36d930eaa831b14453553f85ce07daa9ec6b7069a1ccaa9dc357045a22e2a9cc337288954de11a8266aa6b08d41565533846a1812a98c6db2a5f0d8ca7f552d85c654ae0b08346aa531b6ca7f552783920be2a88c6172a21549635e83370e21548e3088619158d548698285048ebb191c3ae551f8e5e4d443a4551d87ea534e32194d2aa37178428055178d6e545a3adc6cf0eb5546604a802ea9d31924a7455178c321cbaa8ac4d10dd54d0e3b39342aa270b1c1c154858c2e5212a88c6191535543e4368748aa1b1794282550b8b321642a84c161069217949d455078d6e1ccaa82c0bf0c4e08d41638266aa0705fc0c1903eaa031e6c45e54ff8c8e1d62a7ec1a7011153ee3579472a9f3180c13354f7a6220d0aa7ac1bf005d53ce1d28492a9e311c424a54ef874212423f5c6470ebd0b163f582c4a9db0ffc28754eb8c8e110aa74c3650ebd539e1fc94cea9cb08a41a58346a9c708a4a70c2e3068d537e3128740a79f12640a883e509f9116e9e7845aa9bb1b0c35794cca9b7188c96954d98c221ad439754d78c461d02a6ac6dd078a11c427184c0a9a70f1421e54d18dae19043ab54cf8c4e02fc21454cda5c614042ea85dd0e5e4d443a254cba5ee1d22a64c86910ce1e2c96a94c78e5e53162e98744a9870e9c2c754c1899a1b9aa5fc473092152f69a88730a97705fc25254b98e624ec41a154b78c821b5c1f083e90b1d52d632086d70b2e163c10a85d0a96706a42b054b188e21242a57c17f208d52b6463872ea957041c99a54a990360e72a53d36b0a0152961cc882100d1528e3588574a9430284220549f907e22b2a4ed13922521284801549b83561582a4cc71b06b60b8c9a988a5119d525e42e868ca92b027406854938d7a13dc38854918f1622baa47c6b10b3a1ba2a46c7ef0f25522ea428504a5070d6c4048856a0bb44dc82e8187250552268a291390dca43e2a43c7930fde0b0aa42d3490e6d520e1ff947aa903048c3dc8788a8ff0b341658088a8fb14641f88892a8f711cc28754798a3250f2a3bc6490eb951d61718348a8e7147ca38c6170e5d51be357946d8c2e1474a2a946ba6921cbaa34c2e3114d519e25784fca8c3188c39c545588ca1474a1ec3f10a0150ae323852f0ead504e77981871d8d4fb636c853726b14f7610b81d2a7a7087c2e553c785aa0b4404453c387e214129e0c7930fde0b129bbc6170a3e4dda9d6c4d10dcd4eae1168348a6871b3c9ac40c5818a4d0a21fc5f7087d4dc61c583c6a6b3191c3ab534f8b3a1b9a9a2c13b267d4d0e3c08788a65f1c6c9f653278066504a98ec72527814c6e38f93c2a5ff1c6c9a152e18e324dc27fac35725c1028602680a089373fd424d52f181ca4f4a466c60b26b1230631b93449177014c99748b98e3e4bfa459c71b28c122c62b294548e9b1c6c3a648ab8e4a50f2454c71f25e1228e2b293dc913f1884a15429180a20a4244ec71b2759) (q (ReplayFast.packedGroup 6 0xc2cba4574d83fe08148cb933722995d2e38195f8ae93465cadd81fb22995b7eb6f90daae8f3bf4ba2c1850302405c0839086ae8705b4843574181c2105405657338dca5ccab9fc41701595cf604780acae6f1b6429b87eaae675b7c8e0571f879a0eb21ced71f2e66421c1ce9017031a5cdab9dc4730a295ce620b91d2ae6f47241b991d8adbf0de48ec439dae3e0544b909733210e5c7c0a88f8723a604a408591d52dbe5b740a8812902125c9c6b98d750a72191c36d87592b8a0de43b391cb06424cdc1ce914cae6b104cae95733ae3e05440b6816b1ca65cccab39016ae673e1c8e98151008e03e409681150f661e8c8e780e1082e02b40468efd009a03ac8ea8437239a0f34ae98797239607e4b97c04107ca0222b8fd0db2e3e4754b978f8709160464b73901702fe421c0b791cf2396474c72980dd0a820f4cb98d71d2e495cbe86d91d52e3e35cc6ba811323a605f40bb80972e06405c0238185030e03e477e91c901d210dc0688433239a10ec15182a1239e465c3028541079a039408a87b101d257c43cb840703f6030412f914cae5b57e4094572b886e4732b94c31306361aaab8fcd731aea5c7aa17c763285d5c9e8ea854f23b15c963e381a0ae47104c1cc572181fe04a2184c30905fe1aaab8ed3e910325c72b8fc135027604bc7c391c1202e121424695b6abdb11cc288439d828e0e748eb83e92e3e13f21ced1cf082603ec10383d70ae20e7440f88210fb21edc08a813723820c2c8cb81b12e3e57441f095ed23995c7e2a891d4ae3b10641cc800f0159573602595ccae37006400f8088802f005c00e8088ae330f3422c5717883202b2b8ac38d07495c4e36986d1078d5c46025838929495c3e11085ccae1b2ecc604851d186d5c2e9b897098c861642b83c1352b5d5c1604c809b0c095c0e25996faae0300d40d087c70f921ebc003c795000e0452b3ac20f2ce91e5e01a8796adff00d409c83d90f2d5bf61c4857d075d5a6e310969aadf7051cab356f9807603bc04456f787960e241d696f587325bce40c8824ade310fc1fa843d2baa5b1632596c4886310c421c860485370a3c14d8604addf03ecae956ed805a0f040fb56eb810602142c585ceadd30f9c2e856e7828e12cc09456e580920f442be87930fb2077ab71c0fb27ff04e408a93ff09b55b8625d810b02515b7e0d583630a725b761ff8514adb707dc01280d0adb311c427386bd092d000e413939b00060eb2b6bc03907aa4e6a43fc86f10fd5b4e2fe96d29997013c02895aa998f332c69f8d8905ee331ab6ac0d7195d5b4e13495a504cd5b4632a8d2aad9f15f4aff56cd90460ebab65c6252d731a4c3a04bcb8b362f2aa0ad6b91b9e0f4c6f64d3b9a7650546a956c98f660452b63c0e92d8b025406856c3807e00ec13456c181ba5afe04780aaab4b15bcad24ccbad7e332c1788cc2ad7f0bcc17a8d44ad7b369c2a18daa9a77081c1008d3aad7700e401b8d46ad730f6c1eb8dc8ad6f03740728c8aad6b17cc2fd843c9ad335646c081fd1ad1356610582011ab15a5e1f09696ad67379c32a8d7cac431824b1056b18ade5a1ab57cd930dca37cab56d6ab1862169461d56ab8b3a168461956a9a61a1fc2b53c5711a4d33b6025804719d95a9634d86a70ad615bc0fb836706455a8eb5185430a8237cab51cde70a7e3792b50c56f2d3f086c0e7569d88ca140ab4dc2d90ce55a664308792ad2f15ac2b684af078d5a0e01e9682ad2b166c6a98cd705ea365ab49c06910420e72a14c359285222a2b48c56b141228142cd8a0ead1f523415e568da66e0aa2b45c0cf26c15a263e98788ad0f08640e75685842207dab41c101012e4d82b40c56b010a020c2e5567f82ce0594017567d8c5e1b0c9a9539587c64e52b3cc0472cf23b1a99ed33d09b52146198885109bd59ee2f485f1055959e60248ef906163c3c99b8ef705e23c729cac215272959de40e884eab6b4cd4ada5675836a0732251c4650945585e35896168dfb39cc8b6824723a91bce37986fd0d5559ce0759494ace31194284566f8cea0dd438a566d85ae19bab05d60b115959ae10c81d2acd318e42dc866caccf1b2c23294cca90b515428e9484accb52f43a254cd8a36533233bd3c90ceb19dc2f48674acc7187c33656618d761ceab2fc1911dc159760a18128acb74d2428356598ece1d62b2bc6c70a361344b2ac72f29221b9ab29c57f0dce0e9c26684c0aca314cc3af564f907e22f2b26c8c5110e195a9fac79527e9592e2d286e6ac930bc42bb532b8ad64caab23c3950ae959163bc85b92805518635e876f28c1590e46888750dcd590696a93a4ac7f07dc190563bac2a15da15fc20b01be02acb1d82beac7b037c15e80ab2c774fa43f45639ac2a1b9ab1bd3530bbe0d02b1ac6e92c6721d444d5631ab0a4d4aa68c52f29a121e62ba841b106221e2b17c21b03a558b61f383a4ac5718bc306844d0cad58a61148340ac4f1664b12c2b30cb1588e36f86aaac4318bc36185a52c024d4ab0fc3a10725583eb0788d2ac3b21bc44c561bab2e2342b0cc5a50aee585437456178b4a15d2b0ac86f115d584e31788cd0e8922863f188a0ac23166c2ba560f910e1962b06c69d0e25582e96a8744ac131adc1a68730ac0f4d6c3a256058386098ab01c44d0a3e1512b00d35b0cad57fe5fa8c3aabfb042408586f58dfe) (ReplayFast.packedGroup 6 0x42437f8083010e00ac6b98d750972475c1ee83d723a2472c25b97272e26571225cc013202e03fc7c387d70dfd0e7600990170212042c37f8083010e35cc6ba839d079e0f2c1e891d12396475c37a84892e4e12e4afc439d8026405c07f8f870dfe0e748cb82132382083c17a914c8e0703dc08a439d8026405c07f8f870dfe0e741d9857d104d0e760099017020603fc7c380f72b5a2092081c013202e03fc7c386ff0106021c6b98d75027204dc8e891c12bd657e4381972709664752009c6ff0106021c6b98d75002612741ce812d026204cc7c391c123a2040cb93439d80261274729839ca10f5c241e34efd821e5702729c013008e1c0425091cd23aa5bd421b8efd239e0f64729908702023e1c01a87950f425d14ba790daa62f105c3ddc08d0f75394e00991d50942473421b818b1df91eee06a80ac80271eec86d91cf002604b40988f8723820404843818d262d004e00981191f0d095e12b8604802700d402386ff0e025d44009939b07b6209e8eb87d784360884afb40138f76436c0708e532e865d4441387d701b63bf437f807f0e02008c0c6974d01a247248e6826d05465c7c8cb801303b55d4607b96c8ae9f474c0b68e53082e023405647bb808e1c0407b802b025e05fc843810f021a04047c38035239e03943dd9480ae731efc09156ef8362076ab6fc03907a64e6a37fc1190dfd5aae1f080888f770f241ed83cd23ae47346b98d7507a60f648e591d1091212d435546f7ad5657fa081c6f70e06040a37fd1cf2dbe5d3c0a197390dfe475cb7791d107ba1eec7c3870101ee007c00c8797022a012c02280090f66473477e881d01d602241ef91cb2ec60e62ba7d7390dfe475cb7791d107ba1eec7c3870121b6473c2a19700ae971e9cba3c83b08b15ce637f91d72dde47441ee87bb1f0e03dc8e780e521b6474c29e81150f6e214cb9984e0ae6b5bd48ea56df8dfe475cb7791d107ba1eec7c3870101ee405c02387972dbe12848ea96f523995b7e08a87b710a60f7426f84db0dca067cb6f91c0adeb10dc8e780db1df95bbeb7790db2dea5d648e6572b886e4752b7ad1cf0f761bfc8eb8f870e025bbc86d80e507a2012cb7a56fda3b21bec37895f8addf1eec7c3801f003205448e796ef239a53f407b83e52eca472ab7ac0f70f2d5bbeb77901702a2007c00c802b1ae635d41f0808901d63bf40c59087021e04348ea95c787c2054425785512b8e0f1ab77c151003e00640158d731aea042c08496ef239a0f8425b8089078e06a4ae356ef8dfe475c8e783db02a21eec7c3870101ee007c00c804b2dde472c1f2975701115bbe08390872ec65bba3ddcf87025601940968139026e405c8e891c1020e421c3dd8e53011e5bd48e596fd239a0e24af091ceadfb35cc6ba83e1096e57acba59726adeb04246b98d7507ca5714af5c6f709725c9aaf0c4152bc25d023ddcf87025a405c09b91c10272474409a90db00ca04ac37f91d7003e5be41f083e5239a472c8e783892ec65bd4b7e830b232d1bfe7c3801f0dfe1eec09a813921b609ac8e847bb8dfe56ec8a68f87003e00643dd91d107d209ac86d95eb011203a4ba355eb82a657aa3ddc7bb1f0e1c0407b81150f5a1ecc3e9881d2e6a101cb9591cb07aa11141cc91cd00260f8c9ca85cd232e15ec0ef57359f0e03dc26691cf23a65ce41f183e7239a5cd48e55739892600ac1d2572b81ee04543db88532ebe1c0400f91d3239e5bfc1ec80db0a7a034c0728efd09b64e7486d8143202e1284b9591d48f7756ec3dd95fd9f0e57de8a695eb85ea470237fcf872ebe394cafe86ff23a203dc380974f2ecd1bfebaf870101ee007c00c83e90dfe12248e595f7202e04b4af580892e4e034c3cb83cb239a12bc8ea55eb825a1c040a8975b21b647341e595eaabef0fa4baf870101ee007c00c81470112034cafb87970796473425b9726abef041c843808f00320fa400f81470112019409a813721b64704ba880eb2ea6473c77e849d096e47341c495f6abfb3e1c6b98d752e7204b409c8137202e47448e095fd2ec257e2b9cce532e9e3e1c72997692e72473abb4d75f01ee1c043cb83c9022a1ecc3d1802b1ae635d4056808f210e043c08686ab2ed2474425a91cd079a473abb4c0f70e025d9eb7f91ceaebf011cbaf901684d70fa4b3b426184c217c41355765aba65d8e20991d2aec312e4ba9575f8056012c02491cd232e049c1f1858b078d5d7677e80450f2d5d6e0a890db2eb3475421b9746aeaf034c3cb575180fa5be47298415239d5d3e07091ce875b208c1d6574981ca473ab3bc1512df11c06014870123820814ba7914cac4700a40fb82e92c450e761ce91d089bf137cad6884aab3f59dc26d47bb8e0e4762380c023003e0064014802b1ae635d41749751229a07ec103919723ae0c343dd858b2eaa11f4355870127291eee19b91cd2ea245340fd9197061a081c8eb82e92e92405c033806303f203dc011801f003200a46b98d750f760fa4ba9849d08fa048c35587bf0912209c8e583892b3e0ec23ddd1cd2ea245340fd9197061a0ba4ba4901700c603dc011801f003200a46b98d7523a2128409187bb0f7e1ebc41384c90d565d5c8e5848f022a3e1ababc06707120eb2baac3e3078d5d4e0a983e92e4f5c9c27e575180525d3e0fc81ceae9b062c8ea84371df95d260fc974d2382)))) (q (q (ReplayFast.packedGroup 6 0x10f2bf2c1b506495f8e0da81f6afc318b42d086c50b015f7e2d086c50dd15f76572955915d95f6e1aa95e2afb30d542e4550b8aca542abb8c2e72ee1472e8e58896afaf18542ba57d5817e4fdc9c457d385d200ba2cac6df0b290d1628385e506894e8632593a0afa307d4190577dab965df496857cf860a0ab2731c64b0879398673184131cc1021604280830ba15f36b0b961dac3a195abe5c5e1114d542e36688a685031f9c44382810cb20754a8557c983aa0cac19057c78b42314abe2c6410dae1642be1c1d506565e0abe0c71f10b2217c45393bb0bc60d22bdfc52f0fd55ef62f7860304d15eee01f803b04c15ee60b497b7820205f2bdac64906ce1722bd9c0bd016e0342205c40b0cb55ec6306860917895ebe0158168a4433bf40b44e65a442105473253258c3e4c92bd6c0f101813c6681b81851e315d0e87a974320495eae05f817caf53168432c57a798de5e9662c859d18c95e8e2d28c68af431a7428b579f883e108430256198c125862bcec79b10e15e6e3188658af331b442c8579782fa03c4a2b5795ae8e01a2bc9c5a52f115e4602983c3005d5e3e2cd8c6caf1b192c15454a18bf217f430194a0af17051c09455f383ea57caab5c6df2ad55e262d08c54af0f07bc153578582a60c7abc1c6c50c5a16842c0949f0dd15e06212842900824da2bbfc8830b05529e9d98465294e233abbec22107c61742bbdc2d72ef3188433953478c7219c49a3940eaeef4f7c4438577048a1962bbac14502515dce0fa86df2b960c842cc832b0dd1589e32282a92c4e1642bb8c23b03de0702289c6110d6a15da240d76b2cfe144428984812edf1014017576d83e60702bb5c47f0806143abb4c3f9017e5d9e313842aaecb18242d293df110e585c2098656aec71694bb0d61b2cf95d7e11085d0ac1f18bc304967d0b4a583a9d7c6452b9607d42cc93aeaebb18fc11a82c90c420aa499b8262ae6b22f42ef9734aeb708d43108604a63705849c287490bbe1774341931aaeb34bcc9a89546a9170fc428e948aaeaf4d2c39e85e90d1e1d62b1ad6350cb15d4e1a88227056a4bcca2697518fc62322ba7d4bd26a55d3630586b70d8659f42d288d311a2233c9ef88750f1615dc37482f10e615d26b0493b12a9158a6171834b2c515c0609a970090a304fc4284001808e0002997c565265d4b6e38d92daae8b17fcba24003879e000aacfc3d52b3d571eb4b95c689bf04e426f571187965c42b72c2012dc9117e09e845e9feb1c7c7fa559d827e5672b11d36f2c451c063618700ae3b0374b8e55e9844257a2b90c7750e7d5bf609996fca9eb0f74a7a52e5843a4b92a47c6c5291d5ba60a09720ada7086cb7456178c12585ab62c5eb2da555f636f957cab07085cac1558b81b6562a22ec0e708b954463059510aa47182ca9148b18d9222c2451c6c911450a461088290a39b03a4b6247718ee24732b3cc0452cf1578e36b95e29ba717b46e952db8aca4b6c9ba57459dfa02940b45743830a3c2aa9bc2c92a6d5ce69dd88c90e654e3e367938eae6b4c341a05305a60a4d4ab99c5d30bae56a2b95c6df0b2d4f2e10e93caae4f085c0e644dd843e174226cc4d900ca1372b8fc3e70b995c4e243848f0d555bf625080fd0245567637283308007012c2508001ab3a000c0009738adeb011c0998794839706c40e555f78c961102af5c0fb02720452af2c13f0f2956ee3108670a9eb04fc37284e0801300e440d879500120e62817c0ed292940b608281a0817302e481683d3206133a6a5a85c699cf17a42fc82628b0b1fb43e540b9817240bc1e69030896b0294051860484d70e2c1d240b9abd60e2c1e4903107b240cc1ed9039091212d405c900700a601046748ce72bca107c210848b2b8a161477e94f504d605daa7acf4f044256ea2c2c0532bee161404c94f48b0b1814afd858509ce12bca2085c6abef014c21c8605037e027c01755e5817240c41ec9033200e122c7a795c307b640e41ec90332bca56ee17a902081730e2c0298041079233a467380b920620f641ed903320720e9410d84b52b8a06e4add95d527ee07349b486270c0957ae1c583c9074902e6818838b00a601041e48ce919ce0f641ed903320720e9410d84b52b7657140dc81cd017200baaedc02d0399570631e83f50c3e1812acfd59f0731504636c9410a71f1d8c9c755bf853656b607680a0a5cb086413051cd8c3a4d2a157c0812bb50a9e15785f9054d472e2b2862d1115470646b93849ca7050c72981290902143a8cbc8c527be15e280bc6092c213e1e9c992e50a95394e0a196e12ace14526bac4790a66143a413c69706451ff61bd86708faf187c10f939d08451ed630596088e031abcb3246ff825a56fa37ad3352dc21aaa1cec4bd0251040e3b59410802735cc6ba86ff010e020c0099017073a127408191d12dfa5c9a25cc0e527e9040e08183cf09724732081c1030026405c07f8f870dfe1c0407b86f5239a012c08a87970f6a5d243fe90db06664704198973305ea475c10d914c8deb040c009901701fe3e1c38080f72e6a5cacbae439d8026405c07f8f870dfe209c37a91d1073a473425c81030026405c07f8f87006a1bfc38080f7022a137c3d986e52382084c8cb80492e6a4e6a37ac39d239a004c80b86ff0106021c0158d731aea12dcb9397130d7a57e225cc013202e) (q (ReplayFast.packedGroup 6 0x4bec5b29357324e195c37386e90cb20f64104813f01ce5e52c96c3a3092514b6c969933171606acc988aed0aae2d5c365852d27261d245c28355059e158433a95e9070964c6c998b8b2a8e14b6c94938117124d5c5a4852d02ae64c445e959925e62a22c99c52f325164be10693f48a5b06acc949933117a4b54c979387326a4e045c4993716921474a2a913f0a022d5c0c186830a5a1d245c55937b26a4e045c499292b322a241a88177221205fc81d852b2dd14bbe1ca92ef16f564ce9c08b89035664cc28e86b728e164d60d59929326222f49c08b8921761474c99cb4925e62a2405f8178b2634e1c96a992f0a1211942958b56b25f1774295852f16ae4ecc5c5592da5f62d92c95cf47030a41a2c94c1ab0ab9649e2d28b7ab24b532435a8b7ab22b231446193df10ea6452c91c5992aa9648628d94d8b23f183435f844d0a321d1446988d5105e1e34c8ec41b323762ac2a253a184764e82c8cc3b9087d645e3b08b88b22b62b45bd59138a7210f2c88c3e50082013407693caa92f1c74a3e8465292d61cea8b8351039261cc461590f8bca1072c0dc85d30356436289940529b1642e1ca81130931642630f8672b20f03e43cb590587e2222298dc35b263560de30a9836a64b1c94992559d841a5672a6ac52b29a960be1b0982e8b071b242c159038c3e6022bd8c60b2f615db6173976caaab1854aaa590183725a1ac7fd321011263f6026843e8b1301242c458fb8b3216742c78c6cb1f302a4c7a589f858e627ac7bc07f0ba163d61f885190839509e30a95550392509ac79c62525a563c630a859d2aaa5854a4758ef826a1e5ac76c59d18b563ae1498592b1d318949a558018dae60022f1c85910be229c9dd85e3068d639e30f866d0fae19cac72c34b15c162a63c698a8b1c714d4a764893a6d6224ac70c8690a89637e31686569e4344340c28f20b1bb0d94b9b58db8eda4fb2c6cc76127d9635e0d598d58a561562ac8c5632b22592ac69c22d0681624e36e9892b1a350143975553a5ea4dacaa958cf8c7a1102c66c44d0c1a196ac65c62f0cad63263068a9eaf5f009cbd758c78a36147c54a56478ce2108c2cc9646b18b4bf427e58c382ae05e2c60c15702f54e8639293a0b17f59f446888752c4214f4b2558bd88d21e02aa9d5530a1162ee39283ff274214540b29360b17318442bc58b7836a5a7ac5ac3a5093162ce3be98868a2f0ffc2948516a7d70fc49f558b18e3e18dc1168888b15f1c7c114860f111162b6b0b964b31570e542668490ac971ac4b2555338e4254cac54c44d0a89629e3ba9380b14b0f9424c58a3845229eac50c6b10c2615da2abc4e30a56155ac4fc23504c562762688544b1370f743ca531b90ae4eec46b931ab1334eec46b880710ba11949a985dd0a11625e30182aab12b1134b105893878a132ac48c61d0ee6501ac47c4330c0962360d58382b117094c12d8604b113052c0be588785ae62163109146aa3b14aca8e58838a56620637384cd0ab161fe05b83fb085160c63169830b0fb1684451587bae665d3aa99c64b2a655e8629a83ff2f424d62337c6210cdd61e61a093b10e6d61de3b593ecaf9b1694be65875846e5a7ac39c7f305f161c69798a84af235e442cb53b98c924ee2c37c60b0e5d61b603e82deb0d70efc1c957578ec25d5abbfd8472cf9546e46188bd114e4e1ca8d4845aefe21120f8c23b03e161a61a8974eac731694b1c9616b0cf16842bf58658d864e4ac31c62f276561861679464b02f1c743a288d1302e233ac2fc357115161762b585c71c1d507ea0f944cafeb1b7cbfa585b85660cac1c2585986b259f2c2bc1c92aaa21de43b82fcad530b8c11481c9068e5aa417e585586b658a29c8c2cf2721614e17186c32b530d6431b822d2b510bb62bb82ed0dd161464148458b09f183c3068a96b09b229c42c8500b09718743b9934ab0930d1cbe0d30d10e159460b0871f2a765f0440197cb0a1135d6b2885f71ae9611e46792f52c51611619a81a30709610e2fc8266b08318dc380583f83de0c82bb7c6a92fa6100c28b450faed65dbc287583d82ce101428b583b8b3a22c2c1cc62104cd60de2ce95548b0718cc2c153a7869e08a430c93a6b06b0b1c1be57f181060cccbf84c318b4a30c2c19c6db303d60c62d097df26fa1962b9cc34d2e71540617195012c1160be11a82c72be560b63048888b05705dc0be809702d160a61ab9748b04f084416f5523aa461cbac12c3632e6d040e36d83630205557e1ab955eafa70b9cbe95823a4c649bc372920eb0431b64355581f8a6a1faab28c6d92ca16076619859d1875606e4639470b0330584aa58502b02f229c9b5951ab02b18f4338540f8dbe503ab9cd73911515d6e31f975ab02714d4bda53598a6a4d62c08d80f0a6a5ecca20580f8c3e570ac06c0bd016e0344220580b9e4641040c2910eb0130fd421358078c2e2eca8f5c54123d56016563859d159d027e04f84469df7061477d58038566070c13058018c82163aa99c6252d9654cabffc0eb01415ff63729106aff720bc20d57f98dbe0c82aa0c5652a815fde3d88834afeb190c2c757f38caa4a32b13d2650aa6440a0f8c1f12c4d5fc60948322ac1b1a54b0657ef87b61e52bf6c64b08855fae368858e850f012402282868d3f1a5c34f8712afd301440298596af5318b4bd457e7a6e2) (ReplayFast.packedGroup 6 0xd7c5b292fd16ae13442998b8b0d8612945a483f925d62dec35686930e4a25a44b6839507424dc4b1c967f170a5704c07863d04766032299c35f16ca129c2528b4928f61afc5c4852d16e21af45c38b7b0a662d5c26886c715da22bc3c592f329ce2a22576d64b02062e12252c6bf171214b45b886bd170e0d7c5b284730a3e53ec463878d094a2e2ca76835f0a6a2d92253d2ef15120d7c5b284a729ce2d22253c4a7170a4bbc54498f31712182c2968b7106be2d94239844d0a3e55d45c38b7b0d6a536446288c72616558c9ef88870f1a05bc576865b056609840e1991b0af12bb6317863117164c4c57655758a5a2dc4c798b890a3e1134305835f16ca53ec462930b2ac64f7c443816f16f6182c2d285133006197a977c4a7170a14b45b8860f25de2d24226957517124e045bd876f0ec22e1c5c586c30b4a18bcb009392aaeb129c5c2852d16e24bbc5a4844d0a3e0d4492a5563918e1e34462882f08e614541f6991ca9fb62ac20d5363872a1242985c8c70f1a11cc24a84cd0a894bbe1af8b6508e61c944b4896d25d6059c0b29361094e2e1430794db17124bbc35586c126c60d7c5b2847325e622f4c8a92d5170e4e4c98552ef86be2d9423982e10d6e4bcc1a888c511864f7c3f992ef0932044c17e81c916f54d8e57694db17120d7c5b2947b2eb214d45c544a786be2d94392896912da612c5c484a726c62d24975816502ce4d84ae0835f16ca612c5c484a726c62d24975896912da53f4bb48237074259faa7ed84b171253f45c584a715da5d6454454fd86be2d94c258b89094e4d8cc088b48a6c714b45b8936302062e2aa64c2d730714d8e28f8aed2a8e233c3c59930894f0d7c5b2984b171214b45b8896912da53245a4851f094e0d849b154c98c7e11cc97583f90c3e05940b39361264a08ecb3f83a1085605bc24c44a786be2d94c258b890ef22e1c357876b17161b0c167863f324a12945a483f93262187ca8288c515124f7c30c964716f5129635786c30a5a2dc41af8b6512d6259c30b94fb2a3e230c421887525fa2d5c26885470a8a1b9c375819d033e061c224820d094e12943c484672d994d8e2968b7130962e2416798611692147c9b18b8729f6231c3c6835f16ca4a2c239852d16e24b34c22853107fe2d5c28a84d12ace151c0c39064a6c725b44b482cf0daa0cdca7e530ba6262e2a1afc96712d6558c5c3852d16e24c2c5c586c32aea2e24357835f1692584c9ab954729f6230c43a851929921d2497193630306152422784490a8e135cbd988c50fc20d543a285df15da2e145bd975d15120d44a2657b3a90e082410586e8aaeb4c2c5c59563170e1b0c2968b7106be2d241f8851927021dcc5c2862f323e529c2388b56aac71af49858b8b06be2d242968b7112d225b46278b8926ae551c576833706c251ac36a9613170a1de416794fd8672524c9ec94fd070951ae30b85190d0619e4a359478aa1f14649ab95630e9221743419478a95b21a4433936b25aa51e43418748a61754c49858767170d4c2ea98835f169214b45b8930b28fa60945ab530b90ba231ca7d9916a50f0d8c3ac5221917e1522408c4b524410eceaba86fe86bf0d7ca98835f0a5a2dc4a6d8b890a36204489f92cd080e13fc5c58539250e0ecc7a28181104b21b49b1950f270a217433c85d329590ece24e843725564aec1e696f70a860ecc94d92c5104a12cc24587af20ca1bfc7e452878a5a2dc428d92cd09fe14e45c58183030e06241ae886d20ca3d1457680cd024a4a1a408c35f0a5a2dc4a6d8b890a364b3427f81a3034e20447a297b3171614e4c93928b031e06441ae90bb20ca2bb40b59703020e192c985849302d20e8c00b592786aa0dac1b7944528ca2e1c5c286af0d86182ca8f57b383460d8c945818f032242ec83285372acd20460d381a306be14b45b894db1712146c966881125165ecc43690bb250e550ca4a48118866536c5c4836f24d247fca6788111512092474e57b386be14b45b894db1712146c96681a70866068c1aa818d20ca533c54497b3250e639e467878b25e55eceaa180d12e6e008c0945287886614b427f896d171614e421d98e72a722e14c328b86902302fc544835124d10d7e2968b7129b62e2428d840712d6259cc939931117a231c9c3878d2f66066c1b9837906f6069c2a38549250e48ac8fd83d9041204fc07387950f422044c9c8f4106be42e40af815b015a5bfc74c81711f8d0d7e0ab949526c609b41af5939831e1eec85c816d1d315ece2968b7129b62e2428d9927326222f49c3913b2f663d040c0818926c64a1c1b18b8aaf6714b45b894db1712649c28d913b326222f49c39939217205e40c197b306c24a1ac9cc4ff02ae02749b1850302d22e2c232810116ae05f436c94e92f6564de0839935813a05a2c93c52d16e2146cc9888bd270e4b54c93867d0cf21abc2808b870bba1d9c3a28b8ab24f14b45b8851b326222f4c9a92d5118a4f7c5bd9927170a187c3b58b8b2a8e18f41fa8aed059e591ac93c52d16e2146cc9888bd326a4b5446293df0e4e13fc3269927171614e43bf954708e2139c35e8aed092254149778a88b24f14b45b887670a6e2e1c5ab99272cad64d63088b7ab26353645bd452d92d6259c29d852d0eea1db43bd877d17122e2c5c38b850c1618bc36186af30ca234c468888710ea))) (q (ReplayFast.packedGroup 6 0x5a44ad8985287618cca7b9353113a234442194baa9ef061c0c18fe0a9af18f42f7866ca8ef0f8421e4c718c7a0ffc39286712b5a1102637c3650a5e51da631d47d16ce618c5b64c578ef2500a5fec04f00a6132a5e8c29b01412e361ad954f25ee4eaa1f9c3f30a112b5e36a88aa9497014cb554a49971a2ff46378bd114962924969862518ae54bc56b4bfd97a2233c3c5834d2866315a5e8cbd118e20d6c5fe4c258a6a57b25e8c59111ae30925dcc64706c6172259ac1452acd164659a8c570b2263cc56b4591966a1afc59a94f7177231c45c696f303920d2c12094d70e822f442f48519274a45ac63186df0b215bce5c68a4b149254be46887f311a61f849ef861504520b8c1a586b90392555412682f930060bf42bc83d7041650d2a7bd943166b31bca978ad7166a0d345c64b35971a1adc5dc851b05c60584a7b931106ae54ac59a85d72a0a522c5e8552f98de2ee428d9517117a4c349c38351171a08a42814bb997721b0497d8c25171a54bc63798f315ae556e1a5931aaa5f2ee436092fb184a52f61a6931aa8d30fd42204bb98d8231c41b18bb88ebb14bc3ae53598c6e232a96dc6cb3131312e31982290c364b6a10ec21d05bd312630c986898871474a384c3d881222225dcc7430db62ee261ad6f30761303e0c08f24888f191c2234bfda70a1d249ba86370d96318c59a938317f92fa623298992aa60d2446785df26a51d763b6875c97735efc6384b7587ea5fb258ed37526ca22c255fc67f0e61235e23998e28d83235c62494bd0d82303c58e98e291af165c5ba8abf328a165c5ba96292776235c61e9940957f1d84c9845978d82303c5ba859717723124c748abf186a18541a582e30d7258a40e4880510064f7c3f9857905fa0e5408986bf28112ee6a5e86c11772303a3abc69d0a161d5a5dcd8e30d3a4d6258ec6c108e6303a2cbcb7506b6165c62546c1a8d22fa42388b1d18921afc3608c4b0e422dd438f94db0e762ee462183f10c5e1834c7992d3157e17ac1148c350ac6179c3cc87e310261b8435582e706961ae40e481d122d6094420c8578a8d32c746249945163a3124a34984b188551a65ba82290d82312c31793b311a21b2c2328b1d18922dd438f952f0bc20fc45dc94d70d5a51a2a97c6c1189618bc9d988d316ea1c7c39c8c348d832c7462486c10c462ee41f8952f163a636462446c1963a31243b086c08e73158cc1646c18d821ce455f552f97d21194c9e885d31f62dd239ccb1d1892556c347952e8d831ce45ba822905c60d2cbab86c13273200ca9546c1963a31243b08b750e3e191c9f68be908ca229c3609286aeaf158c61a4739963a312435687610e7154f605b842a963b2dd4c9c953d0a3a2ee4a828b1d06ae5d5aa9ecb75069a0b8cc9e885d02c254f445e930d2a1a54aaa9ed53d16e964e655f861916ea0d3c11482e30d6e64e43c7c78f068d652e1f8851d0a0965262b585ccaeaf52f41b19756b2831d846254c3d96ea0d6c61e54bda97a184461a54bda97a0d345ba54bd98966504a5e5947918a569e9ef9554a97b312c61a86b52979232e46599470cfe569aca3d3530cf2232ac9ecb75328e31241a6993ca77b4ef40fb593db28e3124463993cb28f650c625880716ea63ccc2a8abeb28b63cc55f59438ec24e02ca0c35b16e964fe3058730b27b50cc61a593b8c261ad428e8736b2630d6c6255757b2625d5c624593982c22dd2c98cb750206310c30586b705c60d34a5c983302c2303ac93c21b0399649678890fb030a40aac69d03b030a3c72a5ed4bd187b4e143a493a50c6e1b2c61e8b1d27062fa2b9ac097005d2026345868306b220249d55733ae6661ecb9a873097174b440fa8437054d165e1ab954316391646b3a8597171616429d8d3b131a5647e77581911ff564762cc85a530025e92c8dcf0f2052061487c450382c254ac3458502b22f4f7c289591588ca63ee0b08508912b0d3c44a93b1286562ae89f875522754eb636393acb12718d42bf55378c4254dab29c6c52ca559b6310966cb0c3180c21158458b3a16946398c6d0c7263eac1cc35b069e5d3abe4c5992f916046c5888d2b01b0d64b07580384a2037c12657d1a57a1554897551d9612547459857c98c721df4b3143bf877e10f2bb4c77d059e19d2b66c52b09815a663f682bcac9f1b0cc3295852c95591eaac835eac37572c5845601a6a24e12ac6c359270955f6c4983c529a655f40939378aaeb4e143a485df2b193bd62e68674908b3bd48b144a9908a12a2ab1c2b908a2196a451c3a70b36228aa76c62f27094d66a159359181d4c2e2cd98de8b03230c43a88c511061b1435686970d1e1604be486e8a60b18fc99252ef8eda4c3a5c5c3e3043617425c4c77d2ef52e1e34b868f2fa12e16333860496f71db4a154b718c420b243394b658ce217bc21e4b578d8a182c2d096549693182cbf0964f0e5d2bb607580d0913b4c1444e4a898d86586cc32496d8b42166c62e496b89e625a635e87108b6b5a642da4967b0ca14ce22693088a5b191c21e44a787c20f1a252c6d30e250d7e1af8b650a5a2dc44b58967094e1ab435e86bf16f62e1c5c48611094a2d242998b8b0d864bf45ab84d112d25da454481c925e60d44bac88c511861c049ef87e110ea177c317955504a21bac12685a901be0cbcbd949698a5a2dc425386bd170e) (q (ReplayFast.packedGroup 6 0x9a45358b9706d25a0c6e2833f1a21144e2cf85fd0bd615ac305851306560cdcb5885c729ee1adc6dc834d06a20d7c5ca8a910c5a1b1413182b32c69144e2cf851310a22fec665869b0be617ec2fe86a70bd615ac2b7856d26c656940e781d1266e021c03f826706420c9405a8361005e034409383c708814d8e2898cc697f715ac01f8a312d2a2912428c8510d4e1a6cad6832106c215ac2e3982d2da25a042b695392eaa04a401180d112d717cc2fd844090a315ac2e385130d4a1a4c38284948a27167c34988510a26500cb55451390a200f4665811926c2144c393859f12d653dcbf68c5f1b2e14ec0d5832f1a6a6344bc4496b8d6e00f4665811926c21a4c9a0848b09ce565ca9e8bf3183a51b45e348518a26332c2cf860b0d361a9c2b585c7282e1c14c6c832106aa0d84c344513807a332c2cf860b0d361a9c2f5856b0232046c9b08bfb0b32171cb68982d0dc625aca0b870526c65ba424e98d906420d841b998990a26204c46194d92b2e61fc99145138b32182c32b86b50a2615d41e988511b220bc46d558d9ada2046c3528693042a61769ce8490a82f60b42b585c72a725ba24b5c77b12d52fee01e8ccb02324d843938bfb1b2e505cbf6853b035634d409d98d12f126172c68c08b080e02dc64980dd205a02b2bc4c13b0a7615bc2b69789074a021c1e483df039e377c6f68d530096039401b820527e95e262f985fb0d4a15ac2b686930922138c278854f078e10f2a0bc03d199604649b086932682505c24595971c0654f4991d7890a364c8abc4cc130a3e2ec2a9ec5fb0bd654f25fdc03d199604649b086b50b3e17ec2f5856b29ee5e242cd848b09ce565c5fd8c2328da54f45e755978ade15b4acb58998c6218b459948e1b1a215d2428c1c3099a195c32c80e704062144690854311c161a65959749170560b634d86a7064656ac1b08d5aafdb1dfcc2e57898b3e1a4c2cc934129ed4d8e44d88130d4a1a4c35a93630ae95d5e074808885f30b8c1a682f8ade707246a94d839aaa360c1238c949ab708549b748e19a7e36446908d8f006e04f41ec84e1109e4e6c025804911c236346ad821526415b462b5808100fe172ab59c0ff005d5aaec2e94f78ad653daacbd67f274553dea7b85a50b3631aaa7bc56b2f12317aa38c6551b05505e34d869309e61c4a9e9d6b31c054cc669a96d11a3d319e0e48ada8feb0b8c35c8229039251343fa82f894a31a94349871187ca12522cfcc5b0ad6319c2fe85eb0ade4cc45c8871127a6167c1999597039e51c22cfcc5b14a229542b58c6729ee36246928d731b72083409d80e30b3a167c99f53d38e22316c2b58c670d361a4ca0b93d306d20dc4b5554179722316c2b782cb058e073456d834b282d4f4e5c88c5b0ad6319c34d86a70ade4f4c56d95972d0a0c82acbc32b066e2924358859d06960b8ca1353d38e222e4462d856b18ce1a6c35396cb05a231cc9b78321066e29241a6859d1b711c465c893310d361a9c2b585c7066e565c388832106fa0854163936e8e2315ac2e39331066e1c443bd8c4718b617f45c895972d9631cc35a85990bd60dc413181c30a26204c461947327122f52388c56b0b8e1a6c34983870e220fa49e956ab8e1e29242ce8e0eab5b1a6c2b586930b8e085438894dd87d2172a998c19b29ba2e4499895972d425b140b88cc6ab2f166462d856f15b6649c30a86b9198e0b8c1a5811330ad4cc60cd94dd2b2e29245c88c5b0d361a9c349870f0ede0dcc1bd8c7306424cc456d9675069e505a998c5fd0bd615bc1319331039d565e5c88c5b0ad6319c371859d0b8e36e4a7bd4f72d960d2c56d54f7869a31caa6ecc5b0ad6319c2fe85eb066e171c52496b10b3a354c69a81c906ea51c61318adaa7c70bcc17a916aa6cb0d841c250cb898e2d5e1d3858292eb565c4614583a74a4d942c14961a19643941238e3492a744fc9628543257522762a0853f256921be23294dc8a67185c35785a12c9a51c2258c5c30b8a0222223c6af16ad01ae1ff8446803b0074010c05331f9007e28d95ad31c10076266889d12c225d44be886f12b6146ca7b894b28d6007432385331309007644e896112ea25f4437895b29ee252c028801f003a01ac010935727c622f49c3945512a614dc2589791130a59069d2835ea7c7146c9f155ada6d61e2ca3c867d188553de029804d07ea110428d86470c8626141af93a5119e1e2c9f1d4d912c921be4ba897d113a2584266853107fe14d44a989850d9653dca5d89732726233c9f185e90c860d7c4b2859b10dd53de4b08053009a252c28f853308815186b20835e8a6718ac31e87450a6625ca4bac053009a25d44ad83ff088217a49694975b09625cc44e8961099a25d44a994611296113428c885590aa51f2a30c89d00e601bca3084fc92eb612c4b98965099a14dc4c2964f09ce25d2a5dc63d00a60134a34534f8d8a4d3a437c6110d6a21bc3c5857529b20e5428d842307f2256aa2ec6410dae5fa244ec89d0a9e154400f801d0a52256c0b484f329ee0d7c026807100e625d4a5d863d12e6173c2d0945d228952ee029804d297553de029804d0c8652ee22094690bde252c9a5851d12f922762a7855100a60134266852b0a5214bc4a9895b130a119444e835f0c865fa422086d10bde25d49a594dd12f92276366801f003a013402785290a5e) (ReplayFast.packedGroup 6 0x1a942f5856d0d260e946e784949abf17cc2f5856b0b8e357c3394dcf82e210a26cfc6092f99341e0fe824904ee58f267ecbfb1b3e373c694856d07be0e9402980c30be617ec352869308865a5c6e884952d06341c67e4dd18bf617ac2144dcf97f6030c42880c30be617ec22085f30bf61a9434984432d2e1252428c17110a1372e09699069b930dec64a4dc7879e57926cfc3a7018625aa6c5cdf3094233ca693c34f0e6d1c46352856d0d261c441d248518bf617ac2b68429074a01cc528811910a1341e06185f30bf615ac9b88443097a326a470c6b50c222382675c1432acd32ae02781072e69322638285c697f7655c6558c8917f633362fd85f3088532262a78dd097f72fec675804d1b163334b5d8d0702fe367c6934bfb9b9201346c58ccd32ae372c655853b007a03fc9b0808b012a32245fd80e1015a1e9c41d97191b8e0f84a0b4dcdae961eea6cfc1ab195535865d78161169d32ae65599569a8f1a6c352804f00a6131a655d5ab1b9a12cc67596a5195601446b0807100e656ac6e68dcb2d2e371c6c58ccd0bf61a942f5856b0d2605ac28a874113ce139c2be99491b9d32ae6e58d8b199a00f42f5869332aa04649b0953d1956349c0b88c892d8a367c3a08d4717f664c654f98c7152d32aead58dcd096632ac675568bad5a1b02ad5cdcd1b16333434d86a72dd25a2c19495ab32aa64c429c55abb2ae5a2c6c58ccd2dd20534ad58073066e13f24f3c9e71412146c521568b9b1633346e6805132aa655c0a6968ab2af1a943498490b2ab362c666803d2b2d5a966558d26ad175a5c02896e9007a17cc2fd85392d4a084c9b7844102325a2ab52c69b0d4e1a4c19196a50eaa021c10a870f09f9546602695189957362c666817f030a341c6ad8caaad5b15acb56595381fe4d826bbc0ff2dcd356e02696ba9a8f092c1248d471ab635dab9ac56f0ada00ecb9a595184220a4c9b7594f848e650604780df0155362eca08d8b05e6367aca6c8af0dcd21e63098878b28b0a5ca4a5941ad62367c17b8d46b27b03e40968122b2631d546e8400d801a02aac7ec21f0cd6172ac7dc1ff03b55a06b408d9690a300f442856f38ad6171c5248c6915ba25b4b7956bd8b3a166c5244c9bad7a05fc0c08c9aa6bb19649ae993eb1cb15ac3bd877d0b8d5af666f818b19415aee01e856f0ada0274080802eab13182c3088c5aa7f74fecc728b96ab0305c4c6a5197a32e34a29a6d34d07ba0f6c6f2534dab1237e28cbcd1b0afa34d26b5cd6b1c1d378630886b5232e53626b5cd6b0afa3782633ce0f1ba215c46aa451398ce316a22fc51308be1a4c39d4dab8fc609426d1d5552f8258a26c4c3e91abf087cca44d5b8ade5c9a5fdcc89082e37223facd1f048a349222fcd890fea0884289864d0be617ac2b583370b9a5c7cb5883e307d25aec9a68bfb27f635146d38dab1b46012cac093910ce6356c1ba8d5f1a4a07ec22f5581ad6235149a6877d06f23494b5e8c3903922b0a5fdcd892d62144c9a695808feb36243fa85131b725ac46a9934d17f64fee1a893faa69b17f42f5934cae3f15ac110971eb1d3321c6cf84151b4d6386089817cb1b34c8c62658d1a84a2432c4ccc7d1a3e091c68b4cdd84ce073264eccdd193a061467e5789842a07dab68d5551026230c97956ab87d26522ad6c3cd0f2d54e6040807f3291362628995392da23624b5585fd0bd656b2ac0d581172d5b4634d86a72f120dbc1904d89aa725aac665869b0d4e5b4419198690bd617f41318a91159a2434663834d0c2203fc0b88d451b1235ccc149361190e0814045963cada354e4b5585fd0bd60d541b082632da261a6663835102e260b66a28d73048e321abf6cd7d1a9e091c646578f9ade34fc1238c82af1315ac2b782db059e07daa9cd6ab19961fd428986a50d265e2414882db05ae0b74a9c8ae1121a2a44663834d028236e49e4939d07d21242a9cc6a70d36144cbc482cf05b64dbc190835505ae5aaca9c57898bfa5aac2f5826306fa0d541b096d12a735e245cb8bfb2a715e269798351117a351498681c92c522e0ab68cacd15c229f454896b38c225d22b55cccb0fea1a6c353856f0ada00fc0e893372d420c946cb96c51b720bcc05a96b319ad5a9e0f48222ad2b37642a08dd4a82f15ac2b684b7078d1fd63fa85990a26505c34d85f30d4e17ac16d82cf26de0c841b8866ca9ef29142ce8a60a8b31b9499f47f58fea505e2cc85eb0a2617cc33847f58656505c289856b056651641bb82d70fea2b341a88dbc8feb53dc2ce835f0fea2b52a7bcadf172a1fd61a887f4a8b31664289869318ad505e28986930b3231842b58c6d0b3a315c63a42918d361a9c2b5856f06460a44ad55363ad4e345a428c17102d651622cfc519185d144e2b586930b3e144c428859929ee500c3b7978f18c12146428856f26c6365ca0b96cb03a25a066a982f11b71505e2898b970a26299c42893631b2e332c34d86a70ade15b46dc82f305e20d2c66b8d5315c24cdcb628325016a5aca9b1c8510a261a6c2fe86a70bd65a849b18321198e505c96983712b5b2e5c131958197f62b84a9cc34b1a894d8e42896d12d0215ac2e38ccb0d4a1a4cad682150e0a4e74c6c849690a315ac19b85c70b3e53dcb588d530a2617ac3498db92b0221443a08bfb98c2072457048519b7217f42f596cb04c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4420387030f9220d422b8d7b1933038c0d047038bd62fec148848b0e2217ec2148117107204d402085f30f623224381844099131ec42f58bfb0522122c38885fb0852045c41c8135008217ccb4b84430e070254381936090732fec148848b10725a5c66a483997f60a442458711080e045c6638cc501c6333c66883cd19a61504644846110761f3c41c87ef0bd617ec21481a100c604bc1618cbd04da32ac65f81812d8e3262644ccc717f60a442458cc50ad6193432a8cd91912335a663cbfb052217ac24587110bf610a40788bfb05220f9402085f30bf6331cc8893e1279533fe66186fe998f2fec148848b0ade560c6634cfd879a4e6a678c3d12735337614b80d099871ebcb924cb98ade35a4ac18d3a996317f42f5856f19ba34f2656c0ed328925761a6895c99530bcc6d34ca581f61e5a651c2212739320e10682071b1e5ac46a54acf8942136a383c04f32a5162635c985688b70f6422c93d109b50a4608b8bfb00821a942b5856d0d2616241f383a5092a046c20396a1159e05bc05e8cad052265242e59321009e013402180510dc619343838851190637946a68dd71aca0f3401b845a99074bc4684817f19dd2b3e2c4856d17f60f9c6e883a48b0b06842c282bc94a3012c51bc3cf27e91c1e09e812f19e1165e250933c8b13045c5fd96a3269a32b4652858910a2330c2cb8cb11946320c6544597822e2fec2c485f30bf6165c09e812f19e2013c65c45979986045c0cd85970ac22fec6568ca50b12214451b934d14a21c1c103820b06ee34f2383cbfb195a32943838045022e5a8c9fa4707806e1c1c567816f19fd330e08b8589146e32dc0c2818919f20c1c6e24597822e16244288bfb195a32949a696a30b2e330c65b8df91aa63604022813d006e080c9fa4cc38be617ac2cb867117f6162408b96a30bf65a4465cccb9052132a609e80371951165e51b81172d4617cc2f583770b2d33066c58dd88b2f514c2cb866d2d5a383a51bcbfb195a32942c48a36995b021c0388290994b15bc0e74a37822e2144660934d2d462fec51b8cb7194a328c106803727ea320e0258043195a0f7c1484a37946e045c4288cc1269a5a8c0228a511906330c6858d1119fe083401b939b109e53d2661d34d022e33044288a372d462944641804502de5a04567992e990701146c78d931b2e340c69f820702de00dc3c88c8327d24c5a660c13d0276364265cc3df088132a610393f4959f00dc0198c7e94a3060408b485181ca5b52383c035006e330a2c4c589009a2fec52882908b13356c08b819b009a15b42b78bfb00820464017809502f10a4602086a50bd615b434983a5092a61fc08c9360822f2fec65c811705221624383837910a20f7c6e74851809a1c1c42881712d8a17ac34987410082565c34d85f30bf615ac2b7871303a20dec0d59681085219c43bf8acf19525e94c8e97c699535bcc62e4acf835615acc348acf14922b442cd8ac8959f5abcc6396ac90a328dc383c0eb009a01042fe856f09160f940a8871101120dec1bc938903a21c1cb5380d08e0f025404e817a8b13045c65c8cfd17f6214464c837919520bcc6524291822e2fec148885117f633f465c8291146e16d4652848b19320bcc654429199722fec1f385890ada0e9408b85f30bf617f42f5804d01d61c1c0a88429273a025410a829101a11c1e5fd8dfb022d0a461b982a8822f32e467e8bfb19420a4408b85b58e0e5c7a2c4c56b31f9045e5fd8cb919fa328408b8cc11a420a4417a96a11a2d045e2b6829107ce0e9402680410bf617ac2b7848b1a5a34ac21483d901d2025401780ff022e337c9ce96a1026607e410a821f1a2e346c68f80370362039c2c442919a6a16d468b8207006e013402085f30bfa17ac2b58d2b07b634a42458d2d0522347c99886712d4a039cad596f519be03fc9b0809531320994567830b0bd615b48cb83df30fe0e92ad5c0e7091634b40268041106a34bc29e811908c24d8420b809518f90a466948d2b009a01042b7856d2b56038463e8095005e03fc1bb8290ab5716d4ca88d291a3601242458d2d1a6a34ac1ed8d17040e00dcad5939b109e0ddc69094f50a7a34baad5c48b1a5a04fc1bb8d209a5316d468b8cc105ee349251bc6a50d2612522dacd35009a01042f985fb0bd615ac2b7856d1a560f6cb588d21041a579466095a50e2200d409b8d1f266219c421480e701d2025401780f72d4a34b42da86e30f2e28dcb5e8a228b6b0f946958d1f01ce4cc469a83db008215acad584e709f24dc40448d29041e012c8cb85b4ad4b348469a869b0d26133437287132b555796b588d211a6a1a6c2b786930916356c69687130dca56acac18178ab5717cc2f593310ce22922a38c04d008217ec2f5856d07ca054c1d29757085132e667e8cb91a6d37ce110814a9abf51c47074cb997f637cc6af83e509161c4402085f30bf617ac2b584292b5632e42a884e32fcd32e62f985fb0d4a1a9c2b7856d2ba232e40268095005e05b40889417096610f2ad5c5eb09161c442fd842901de0f94020869b0be615ac34984e70e1e4dc4220804d0679357e245871107ca01042f985fb0d4a17f42f5856b1abe10a427984e701de4dc4220804d012a0344c5d9313322537ce5fd8df31bf70f9c6e74df3835617ac2f9866d28a637ec6f78e0f1c0a14f4b454dcf8bf6) (ReplayFast.packedGroup 6 0x34a62f28cc70ede276653385e5008200f4b6c8a17003201dc09489fd0a3623ac4ec890c9a2309248a949d98bca010401e96d913b2119438c8361066e0c7c19181f50d6e4bcc1708a450d9a546a685c4d10d8e1baa681d4251441340627e849299ef4c1ca3e4cf5807a0104a044cef8c161cd2668c4fd092d1796668803d0082124c03b807b26264bbc2f24ce1889a007a2f2d8dd09f9140e9d485e50a05336630b948a99af062c7ff4cd5a18a0bdc8764cd38d521262668c03d0082333e347869d0931331e020803d0d7a5022511d06f1dc63fca4e5c62704c926963579656933706ac0be49718ac6222c3ee944c92671dd439e4901aaaa0d2ca0f48fba982125a475c2c72f75230601e804109c6124a3e6c35b05c60d34c3d42bd846a1894b61426b80a2013430185f705610286024804520a6404476180a1057a23ec711893304d6187cb3a85cb2016419c333901d048e240466390568ccf03b4c13426ba0a6230482b8049202224cc050826b2cea402c47d8e23082a23ac4cd82470ae24074333906684d7415c49988fb1c46012480890532cea172c8059067198e288c4d285710f9a09ac826493391f6388c05080492022414c31386210b96419c49987cd20ae331c4d249338142189c829826b209a415c82980492022028431085cb20ce189c47d8e23198e10544d245cb842a0f8c2c585ca91f7011476182bd2d8d1f361ef9057082a413215ec049202201147618293203a09b40028059206e1f3415e963d1c450af615e8fff009240440228ec3052640743e680a111f6566c12f817120160bdc7ab48fb809240440fa97b50142012c313890f0b0623ea15ec049202201147618293203a0af43e6c04920220904122967520150af60228ec300924044149901d04da015402b8059057a1fbc3e681a120ae150483048c1a09a10c61ef826a8143011476180a1019a0114761905319ee33d421880451d86028407680492022333c82b807f20a617e40dd81f70b16419c3388cc712660d8c4b88a55078a230436589ca999f333c0228ec320a633dc67a8430999f011476180a101da410c82b807f0092404482985f9037617240fb858b20ce19c4663893314aa0d644b840a1808a3b0c8298cf719ea333c21c80a0998f331c32a901c999f011476180492022414c67b8cf5053e10c2663c64d009240440228ec30526084407682df198e40941bb9068998f0114761905319ee33d4667843104a6331a667c25b198f40dc178900a998b09dc15e4cbf8caa0f6ca434cbd8c3260e2658c21106de0c7a655c485091a1aaa088c2e9022132a617a8fa89913169431786110d8632249c94ca191a60bc4c8b4c8991a61c045448bfba7be5922428c5eb2d7116d62da82910d4a05c469580db1942046441c46a58d4a001c1ca8693093120e601d856f0ada54622dac5b501c237bc07082911a56037c1bd8d7a8e23212426d4703800e0e54cab45b59916039c64082911b9231f2148d6b7197a03940698851009a02546d382911a1233740c18dc0852315bcac18d4b2d060bdc6684007997e2fec148848b000e17ac38885fb0851045e0fc820b040e32c2003c007022e20e45fd829107ca16d4a0b8cab2d2a1c0c02597070f6632242a08ca91bdd32265fd82911072045c2da8cab0e065c1c3d9800707ca505cb4a804b028e013c09a80350082379c1e68181273632cc0fc97568b6b2fec0038117107204d401a8cc7052232243d98cc51bce35f467980471bfe3814b4b9695079a4e6c10582091c0616d46c94cc599121ecc003811710720a442a08cef1bd237bc02396972d2a32a66628ca91b1d331608b8839026a00d45fd85b51bda335c6784c89800e20e408b8c890a821bfc6774c8990721bfc6794703800e045c68485411a19001e6638bfb0522122c38885fb0bd610a465f8703000e32246f68d81199e08246cb4c89800e331c6448cd3041a082c6b74c8987b60f446628dd50f92014c6444cd3997e20e4b808116800f17ac3818cbf17f60a4424587110bf610a46698cd7000e333e66a804b079a333a66bccc705222fec2f985fd0ad615bc0fc8d6928e25f3c0fb4ccf822e20e409a8ca51b9634446558cf8800f334c66783cd00960a440a985eb198e1c0c65f8bfb09161c442fd8429022e20e409a840707ca010405e9329197232946e580071a0232ac6704ccf99a6333c14881530be617ac66387030ce232fc5fd848b0e2217ec2148117107204d420383e5008215ac66a80bd26525a2c6ac800709c64dc46bc4cd58522377cb4b8e08800f00d41ed865508c220d43d8800699a7333c14881530be617ac66387030ce22fec24587110bf610a41f280410ad635ec6f6820b017a4ca46b1804919a60f446ea937109c65a2a669c11717f60a442458cbf0bd61c442fd8429107204d46528dcb1a1232ac6774ccf85221c246f7856b17f60a4427393710bd61c2427981530be6331c381867109161c442fd842907ca01046af8c3b017a4ca46b5470385222fec381870b2e3d1c0e65f8bfb05220f942b587030b8e172c27381f904364dc4669811710725c041e68cce99a720e46c782f51a951c0e6638bfb05220f942f985eb0ad6193433987050b9a01c43814ccf9072352417a8d8c998b32fc08b8839026a068265fccc7022e32f607280e31af51c0e08b8839026a331c5fd82910916)) (q (ReplayFast.packedGroup 6 0x545ca0292ec857b0af42c0803d00821dc4b6c86bd092e275436588ef11a6221c47c88e91426267c4858235284a29343178609138a16642cd95cb1481271601d803f0cae196422682b3139626c24cfc8d327be0af4aaa85992b9629042cd8c57149923e624b8a2c91df0af42c093a50e8a2904317940d1499125e47c849691d71adc3974497933e125c3058041057a00f4b6c899f11de23ac4e0c6b70e6123e64cf82bd008200f4b6c861111de50cc475c8eb069a239a477c581118a22f444392d5274a23e44e0862f30c653b44778355046a4eba4e0c2bd281a60bc47f48f98b0223e44e2942530c628d24cfc2bd0d7a010401e96d90b0200ec4e098e7274a271436598630d6e1d1451a9903133e51b467a89ce93830af42c0940d2b961664c7396d11442618c4e049cf857a1604317863313d250344f2499b808e372a4abc03d0076266a474d41d05791dc662782bc8bcb1ad4a3944979a0623d215ec8e9139e179415e8a2d039234fc01f80411a990af62f292f3117a4c3415e88c1092e4bec4ab8d5f2c51125e24b86ad0b021dc44748c43118a4f7c28e886f0bca0af44e08a032aa9125e4e784970bca25e467a89f52ab6160224bc4970bca1dc447489ed25e6125c67a85e5118a4f7caaa89e093db160435786c3007a01046218a071185125e15e849719ea23a43b8859913da280cbb48d2c940716642c0851d10de27042d29769139127b62cc82bd139e1dc4bb488f0892f00f4020847109c6125a478ca2d0b4a29322f2c2bd0bca509447885810ee2273c2f2942512160b3c15e877d11d201e403d851d10de23bc33a94d50b9923c697d88f08bcb27b42f288eb11e927b647588fe8bcb00f402085810bca1dc24e7d8a705791dc651382bd1182273c4748581007a00ec0208a0314b61afc3b88d3b093229244f684630c5e0fc49d988cf26d663042844a0391d20af446089cf0d6a4beca3689ec929f0fc428e94a691d300ec02088e9084a26aa474c8e913b22662474c2bd0076010421286b10ac61604361894f099a138c50188ad117a592c4d194250ee223a497989b0940726242c0871b25aa20dc97d898f08ca4e643a493a50f3604741aa899f05c255aa15ec03d008201e403d82bd0b9a124c03b807b270613f215ec9d9057a280c51d85810d86572c4cf859d1ab10af615e8c4b0b32280c51d859d00ee00f4020807b092634a427e955913c9363602394809af300ec0208ea1253e105495f4c4b857a160451d86c31406312c3a48d291abd35a60e4990c9abf16041ad89569ab34e94625c6b1007a01044688a0790ea1b9c2668492857b01dc03d8a0314760af44a784fd099a1ac42c086c318961b9c45692d51ab24e0c5034d59a74a1602625c5990b3a5564503494f807a010424942bd857a0d5462542bd857a280c51d86b10b021b0c01e804100f201ec4a785990b9a356437386e9099a0cac6af8b87092d357e2c086c30d525dca6accd791405253e15e8581140628ec6af894f1ab251e442e88d5274a572c2c087431ad135662c08a030e861194ae58d591aca4e946b4cd692bfd3596ad388d29ab328ec50185810e8616746b48d6498970af42c08a031476357c4a783f10d861d2446988cf27be4daca3e8c4b2aaa16642ce95cb1ad1312e3a1807900f617444b789c9189635626c5c6e71af3569c45a4d6980f201ec2e6989114810af62c08a031476357c4a782bd284a35a448542bd857a23fa6afc6130c5e16946bc42bd857a29324a7c581140628ec35886c30e8601e403d946d26ae584c9d2894f1b1650942e88d5e9b1723e49c188ee929f280c2c08a3b0d624d5c28c946d07e2253c6c5834f2635362e2c093a527060d7a4a7c58114761b0c50186b125c64ea44a74a3b940627642c086c1135635a452d851f0d6a536445e92d51a5227b4a3693a5139e4e0c51d4a1d8d064e4a501ca27143a280a6b5c44d2c9928766b589d90b0201e403d89991b1628742e68d8d309628b26c6c6af29f6230c43a93ad270627026c5c999144218bc3068d79889a195c6b7c89725aa61926b5c599143b280c51389d9133228745168d698d7e340250ed4fb117a4b542c093a52b9628726b2c5990b4a16746afc9c91ab35564aff4d2d93d216944f04a4586a21c022f2c493099a593a2c0c5e50b0226d44ecc03b008210922c0c5e513b22984518807900f634b42e88a531abe00f401d803f0082572c5228581121a0724c788f7f23020bcc724803f13fb10548b34581857a160247dcf9b05ee48322c0c5e51a5a294c4ec8a6114ce1abc6af807900f635644fe83f10a3a310c46188bd10ea4e1c47d85d12b96291431683610b01357e03b807500f201ec2d293cc91f717944ec8a610d5e00f4020850108c61a0c47d4d598bca34b44ec8a6114a601e403d8a310ba2169497d8a170efe113495f4d5388323a3a696c5e51ab21afc5338d53283626d4696851d13f935662f28d59283626d26acc5e51ab2299c3b889d91a0301dc01e804100f6502c2388d009ab3179469689fd0a3a354e2f289d914626344a8b88c527be55542cc95cb29ed34b697d8d2c9a9b35348be8415230d353601f80410832105c8bd4d3f807600fc0208e451c7a104c7204d3b88e600f402086bf093134b64ec8d2980ee00f4020807b318a124a663c56327e12766a0e86d50bca331c694938113b1) (q (ReplayFast.packedGroup 6 0xd8cb9b86470db65efc3ac801906f21ffa01ec18903223fb200cc6db0eb2006403b812906461a5c354876700ee00f4020807b19a10e5e367965884f71b3c3b2942a807f00ec01f889f00ea006c0818a67121a260435b82e300360af44a1822700ea299c1a886190e3200ec01f8041146207248b28e3b283626d41cb84190e6e61e4462827b0ee1179e36d928680eb650c03a42ef8d72549a03cc6c7292d01d600d8a3127021dbc53086b10ee6294c2d28609057a250c318807900f6174401e8075121a5eec15983770cb2226c40985770503179c47d4075857a01d401f807904820ad40e482df22a9006e00d98f300360a041778c4f12090bbe17788c111c6006c14088e7056a0724524876f123d23c68ab89371cbd238e03a88c1057a01e416f8281003600f401f88e3120a1dbc8ab8f9105ee4762471c2ef1182006c14088e700ea0af403c82df007a00fc0e491571ee24534179914b06da238a473c075057a01e416f803f144223d451382b50ede455c8ec803d0076092c17b8e168e8f0bc48bb428180f2230403d86e30ba21b0c177803d007e1d1c14082b3056a5eec47a88e70d6216941ac89132ec20bc41798f7e8e8f1b0c00d88c105de25bc489834b31e623fa140c01b31e6230417782bd00ea01e416f828111ea6034473428180f2230403d86e30ba20bbc140896306b25dfa140c03f0b4a07248aa401b80360a0452d88f112550a06478874711820af403a803d007600fc03c890b05be0a0448b97bd12363e02140c2ef1182249400d8a4d145a182447886370daa25e4116891311521b244028a410c860a02492c01b1249245e03a88c1057a01e448582df11e200ec01f82f32f7a246c19b8916921723c43a3803d007e3dc48a682f3066e452a478c01b1182293447882ee8e8f006c4608a4d05de1d1c478c2b312151d1e00d82ef0e8e08b44bc4747803623045268931145a1824478803d00821d1c44b85810ae23ee417b924c8e8f23c4177863700360cdc4bc83590e8e0bc448b4931803624c452d493784964762498c01b12572304526892b05dd23c600d88c1149a0bbc15e8075007600fc03c88f105660b7cbde891b14b624ae516801b2c1e24961ac89789237006c4608a4d05de18dc01d80410ef6284c51689250c12225c32d844d2ece26c2478c01b1182293417788f112170ad448548f180360bbc48d8a5b0d8623c44f0889691e324ac00d88c1149a0bbc31b88f10cb124ae00d88c1149a183c485d7bb1215246e00d877b1236284a492d57b05dd246e00d88c1149a0bbc31b803d00760104b6c89d530c6234c4438a2d0c12196c22684251361236620b91e29183236400d891b118200fc4928a2d0ef248da492c01b11b20bbc48d8a5b0d86244c4bc491b91b2230400d942091b32364460803b0ee6246c49282471ced249646088d90ee6247e48d803f22e1246e01d803f28c5245e01e803f22c20bdc7ce48d9b096006c46c94211181236600d984b11b228b2489c2e32b51236600d984b05de230411386370e3618540e4944d12e21f7c40988d925d9238e1ae914e91b30fb401d803f008245c48a68e3b0cd2103c21389b09183006cc25803b007e227c48542ef857a0bbc498801b309624f2177c2bd003624f449582ef03922362177c9c500360af449e803d007600fc02088c129b6245c1778e151eee10547bc42ef857a536c48b8d3b123e24ac35c8563007a010417982ef2c3224dcb6c941d1236525c49248c1857a006c460893c91b363cc47148c1857a00ec01f804129b638ec8b289fd122d179e1788ca888230d34018c359139d006e4ab801b0c9a1c9c3a1807700ea01e403d84110bce1dfc2e88d79118200c436048c18a3e113495d45e7882200f40208493099a255c00d86bd2db2126423985e730c626f467089b88bcf23549ab878d2c062772208c957007a01044ec899308221af4b6c8499131211cc4c786b72ccd10464ab89d9003634044d586ad19122662018c5a527a9006e01886b7057a24c431b801b0822282ca3988bd25aa179c9d989c88bcf0af4498803d00825b644e58a48882300c420888c11391104615e8031126218dc00d894f25f627a21cbc3510c2e158c0e4841125da179ca8b88c50fc20e5c44445e7881a10646d585e688230d4430b887110f6204c44587e311860944208951680631adc4d1801b0c2e00c448988e711b2258a489c34d285923662b186370c2e1c6c11392f3118a4f7c3f0888906a207249768397881e0942018c01b0c2e0af401888d911c624ac48989c506a24bcc0e4822905c6231446193df0fc21fcc43a92ed2aaa0934c0182f905fa0e5c10681372f664cfa4f2c6c30dd5271615e803d00821b0c36589372db2246a4d1c03b007e227a4a4c6cb2cc9006e15e801b2836245c4d183591291268e4cc8611057a245cba489488037006c4d188ff144218442b189c4939f08b49ac48cb869e232a00dc01b057a273c49892f3149222f436189e1a5aa553a4e7d2f3117a4b5415e941b1356245c4e5c6c32a9d006e35b82bd007a010400d893125e65b6431b88bd13924b549d9401b8e4e0af43bc801b0c3e245c9d38948938b0af449886370e3600ec020862712de08b41ac9549100a22241f6842a933f4e4c47cd35130dd23be98692d506b655d2474c8d3110e632a3b8c7e1289916063178658892f) (ReplayFast.packedGroup 6 0x5c4248ac235277123de00c83e9043e4f9a15ec41500121e840568005001e0af23e7c83b0f9e0682479d6e12b6923960728cfc9167450c94781891e8d1d363c592f505c658242eb834084d70ca4190810b2ee90316311932a80030134029843f13960314000853907fe1104afb862b0c7a190c1358a0f126a2734aff835d0e9a233c3c588b325a6293a459c8b328662892459c6cb1392147c39589a729ce240c65e897284d703140008053009a10fc29c83ff0882190c31595f7139601bc036807100e609ac4728929141222cc46988cf27be221c3c592d3142a182c39893d50b3615dc2c0977703860acc67388f291cb013402989cb018a10fc000853907fe57dc220862b04d623949d288d327be233c3c588f70d925cec0ab891525a625f248ad2d3127e23f61718b8c91ef182ca3988f7123260a44a548f78c161b2421183952c22539c47b8cbd12c92396062826b0002014c026843f0a720ffc22086430c56271c3659863119e1e2c4728a4328e62684a7388fd197a0d7a472c0c500a6013421f80010a720ffc2208643138e618c46988872bee24bc31588e529b62682472c44d0c1a196c15a98f311f909ae029804d087e0314000853907fe57dc4e586b70cf24e4c46792f50d5a09ac49f94df122a6154472426b8d5a1d0433f86792e76055c5c6897c83b31ad42ba400183b2000497e80c5009a014c4e5826b132211c44cc89f11246147c4964923924624b696989f892471b0c30b86af2a3e0d6c4ad46bb8d761d02135c1d9000209ac0624911a0ca3d140c2913e919b0604760427d82fe4192135c04d00a6272c238804f04d609f41f88591003a173637084c68b230584aa593a884fb252c0b098192a9654344a1426b8a32146c96989b283b3000497e80c5009a014c4ef899703b2283c31e844104fa2824135892906ba1d34c259357142909ae30182cf28a1076697e89df009a014c4e5862f03b2192cafb826b0c060d54a28827d14121b249a988cd142a0dc49a5427d8dba5fa20ecd2fd13be014449481d926e628220ecc35d0c1a18bc1f8871b0aca1d3446988cd1112285411398f311e500061fa81d900a6013422086430c56272c21183952bee52ec97e80c508e2266424e800104fa24ec49682dfb0ca50dcb0b427d88e2266403980710b9a551c46993df04fa287cb0b8a3e84fb551c46792f526d6234c443888327be11c44cc804d0d920b7c4f18a291fea09f216fc6090b364d9c32c82771e8509f6b0b8964800301cc03885cd00a60144026804f13d624d4aff8a250b220d742ce92a91e864ae48de90632b2a0f3406d81d7026200020ecc053009a0fd422086431396108c1ca95f7297603140ec8a0f125228241ae874d11a64f7c037806d00e201cc238899927aa585c36041d980a601341fa84410c8657dca5d92fd018a031c4f386c908e22664037806d00e201cc13e851b13d6248c9eb81d913e109f649f8a2f149e297c0ecc35d317d048623884e71209031650d80c5136e048497e8a0103b2146c4b841d9818a26dc4ea863d14ae192c4a385f7009a01b40278071299e244416f82b51e06406c8ff8191030a47741b990e4824327540268053018a26dc3258947087e14e40638a6b29ce4bac4888a3302ae26141ab8894818f013402989cb25a503164ea8643148e18f452b864b128e237c50d804d00a6272c226827d25fa276c062851f25a629aa062c05300a2010c026804f20aa46cc9508f35023e04840ec81d707520eac06380c484fb275431e8a570c1a286c2268643148e192c4a3862b009a014c0288a010e3a14641f891b325423cd42be827d2396195a4eaca1b009a014c4e5843f08820fb41fa83ff136e14e4500851925a629ac4ea8a6329f622f49c393a913092756029804f0da6139c4e7c471098d272e2f485ef08812726a6c8a24938b06240c88ff8937b03e44dcc12d2ba526d60fe948d198926c63478695098d26ae71a912d082a446a4d1c35b069a20024ccc053009e139c36984c6932704f409d86ea931f387c20b904a931306240c38ec293030144026804f06c20c7c1bb82a692f314f48974971a9b629aa4b7c3130d55258e21d988e92af0514b7095b692870d6c341868b2aa21d2249ec24932810cf600c833c926f080c13a96ee92630e241e5839a92570f4c01c80e502761e42492c3892e45247ea94853892371b54389491788e21b4c9f2490d810201fc2e7490b863e54fc19149058d7a125247fc6c709a2592a47dc44d28fa4e1c433989c91eb183c11382b504990be61a5822905c6072435c8615118a230c45e93df0fc21fcc98692ed049a600c17c82fd068e0f5c10481371949239e1ea839891c7041c675809d25fa05a2464d02d2d81230611e80cf014d1ffe40393bb10ba232428385d50e691dc6312826104ce06dc0e74765803202249e5821f0e1d1cde2dd866c8bf30064bcb8382857b00e420a83d3294901d61ab9878808317a42fc8268807f1db4a68403b9de209dc86a401b8d6e61ba00cc03f00ea006c00c8a6714a626043da801b003200fc52982bd128600ec48682b5130208b403a8a67069a23143f0944d146100ee01d82b32f7500ee00d8019130200fc529801b0076255c50b403b80ea006c533860b057a250c318803b0082582446288870cb611344da83f52ecd01ee305982880ef191c1b183968033)))) (q (q (ReplayFast.packedGroup 6 0x8b444550d5874200ba860c0d71e252afe026959b012a28841c9802e843b03c410e4341869e08a430c8abf0681414e2d09652a09b14642c8c3f10b21232e11488ca85f323149ef82f92aa9412e0db81cca05b1a5c3548490a03704e409e813f1ec540462fa85ff0881402e01180d09feb027405182ac9fe7576cb164df380a60f8c6f94fa9abf2597226fc4a101f2137a7bbc7192a01335e0c08cd68107020cc364f478ac60b8c38f86cd2f3a15fa7a2c21503813d0e22593449e0720bcc874ed7823a50ec0bf81851dad3b8e88c84191c613a6e8488f5d05ea41fa73cd1731cf2091c8ed4afd86b22bf2743c0ed011139be29c83978c8e0e5a72ed0f91c9b48a42a192269c8f0fd432184409c8b013c028831e9c834bdca764e3f80a208540444e3ba5aa53b2688c62f0c6e29da566c1b903a11bf637e8acd048a092c72e4acd9a22391a565c24b159315c433b4ac7a11a42cc32a90c0958b091c7374aafacea074c16582a8954b3f8c0c28ed88b6f15c41eb85b6950f0d7453647298baa19f439485008cef19dc5434a738b722174a3c46778cee0d845398aa5159a19dc1aa8ac5158e53b446792f505c654ec9d58abb155d2b165528acd0cee0d545628ac92ae2233c71d984b15952b1633b8355158a233cb30874d159538ee33b83550e992b165528acd0cee0d549ba9547158a50345394abb82ae2a661ff973a9347458c90282f51f3d19de543867713462abc5658aa5297a2b324d1d2fb150e19dc5658aa5159a2aec71d851f0a362a6455792eb02ae268a71dca870cee2b2c5528acd06b64a2c4b3957129da2b243bc8ac6904b0d6c0b0882492cf1d34467476f8806101401746779c824e0496985ef0c0e187454386770ede2b2233bc775154a2b343618ac70d7e2aec22682e30d6619dc557973b02ae61944698b8d110e29cc71d98ca8cef1134361862f1af214641f8981711a6259c231882f29f913ee27198d4835f06bc0d68e3f096213ec33b4e3f835e06b4258966e954b54c4552876d15752a961b18aa52a621dac3b08acb0ece2b243578e3f2a46230c43a8843158e13449d684470b322b14c0086d7074e128cc0f8aae9c7f54c43b08acb0a3638fcc718aae954b5cdc5524e41a9b62a6271fc51b08e62aba71ec20927e938ee2cc85a12b962b1245fc549117e1cd2711c4e331ad15fe2cd9554893f1b1c44088752a8215fc24f86e69c3f1834226865e911718c44454e1d87e214642824e178a52120270ac09d056137ee35a946c9bf3183422698de9bcb0f541cd48f991f2618a6ebc7792a49373e1718cc69b9702d40bd4dc9b14a12526e3c2752c792b3e09983cf159d371629f813d2b3d102e3068887081622226bcc6c30e891d361a6874c88f311e42988b489abf5d9446945d98bba1764c264cbf8b721d249c2885d2ac9201e1058cbe8d0b0d64abc45b991aa1d2446a93850a7623549ba94ed0e86357c2dc95ff0c6e177c3658685100e22e46ac4d5f91aa231c28d95608b7335e46af984b11aa16e26bccd7911aa4dd41af45b98e924e1436585b89af32354403954c9abf612c46a95711abe4dd46348d79270a18dc69d4d5f91aa55c4463851b1abd37065458dabaaaa2df26cbc68b0685357e3a486cb1abd36465c9962915b9357e9ba8749270a19e42e986370e5e357a6bcc8d52ad916e631b85b9276e586a6afcd3b18d1356669f8aee9a9b2dfcaaa8a8c9a7f4e0c5ac4d3b98064e0c59d4d2d8db62dea694c76727d930ee3b68c3a9a4f0fc4621851d2cb5340e10797e29a035c140604cfd83da16f4a0744018dbe190cbf4937303e62d2423e840129a52d2636f86432fd22d2267ac6470b911bb6358963b0dd933869b8844099bb0ad4bcd4ca98e3a6412476c037006632a471d88ed06962532668c1a7034612c2662ce871c9a15f474d4cbd87e2529a654c033006e38fc72184a11c3931bec4b95f6926f1dec49b4c578e160e1a625c35b2cf921de43b92ec926f13cca4d4707806e0124b448936803300643834be98032565a258c0190961292e00c8a4a96930064abe4677803219da533c01931fd298600c98ba94b70064bc84a5380325f4a287c0190a1d293600c976e94830064bcb44818032120251dc0192cfd11f600c847c946b0064a3f4a338032515a518c019278d28be00c93e6945b006498e4a2780324f22512c01926f1288600c9368899300642644a1b80324d8250bc0192651284e00c932c941f0064990402f803200ba044c0190111165e099859691b3283c46c91ed082a479246cc41911b1283e72d8e5708263952505c249048a3902503c4191231280e73b824722e12806391982093fb5804c9f49f58c9219040fb49edaa864ef24f4d4130322062480148e580962392464c0dd1191279e0258dc693c71b2c5f449e18d6e61ca2c4c6150b112596300896491f7146447d4901845224024eec6191a4d202631b880893b31abc5a449438696250a494c6b11251230620088c093ab03b466e46678526199a4e4c1fb2ddd0fce23583f2936f1db4637447b88f661aa035c53500d524561b289148143011c050499986c20b2c0f482a692fb0d5cb2849738c125dda4b8c6c3317d25962f894a092b71ae4a13494b8d6258e24a1c6b92d5124ee35b9738925f1ac4b0c492d8d865d82494c6c32ec5000e0998002924717ecba249198072) (q (ReplayFast.packedGroup 6 0x5b1c21f500f8db6242a803c36306f9026eacd97ad013653aa7eccccf0fd5223e0b7888e9fa306348364f73a15e05fc82b4f6d8dfe3dca758c0471d613b4676881851fb1271675e89c520793d9e07283db27e9280601c80e5250d107e023900681671d9c1f28a010a9e02cc0a98e00816702cc05f80b7072a001c3918a010ea65e7c24484830e9e1aac0df823f0eaa108420f837d0516403a7b0c0e301ca47c222ec0e308b93d363b684fc9d9303948604eaf8c1616947a94a0181660e8405b8489090628041b195e326e202f4b784a01872a001c5004a2394463abc76481911fa11156073845497fb3db47b34a018db228045fe8a5299ab431c22e488f99aa223a059c76d0165382e0bf8187214d1616071858481670f943b3836325e20f940598363072a001c39181531ec20df26bac1351e99132e75e86551d8902ce1ca80070912120c24587670e46382c03680b3055e1b640bb8efd099635d40b444cb8db20e540038a010eaa132c1c58a529c17122c51944438886448c7fc8f671c1644c2862c20304124312221c6550885431e07391ca9ec3095412e97150c8e18127aac3d70ae24c1c7aa400980123d840074e838416080c104932922bd39fe74186551cfd3fb686390f2801f00e43ca87a108325c5c00794a49ec31e84af74c919ec2437c7f68c9121d14c8699493208887110c1e69126a65b12d4017532b959a07442b786aaa6534cdc8b25321840a08348aa528787a64fd28bdca1b0d5540268049189192245ea7b6cf610caa3db2916c4430caa4a1a863d0d90caa43da1b3c367063d409e01b857107ae5a4a807c7230c0a0a3418f5007809601248074eb180920114758500587a6150420995f09f374574103922c9ee7401c80282f72041335666a82f305ea431a7afcf5f1f36081c7b94f5f840a08347bf488f911e3d8c1788f5e9e1b409c0c28f0ca00f0bcc17a9006a03310dc8f44fd3a03242240c88fd2a63b3c1c846818b203d40660c7818b20314c1ea5487a09e0b43ac0bf901e807b00f47598f05030e1d5477f50a393d23ca488a8185208d3f7e7ef81872145115622a80e525de43a2978d73709f94bbe61886c0a5c700940148168a3d703948f552c387a6578295cc137026a04b47f74017802e05a2954c3d30735169e2d785a70b463142743c04d1d0d4a8600b80c09d6f06c4c7d4ead9d5e3adc0c481871d59395e72b92bf07a24a8a72bc3db079a4aba715ce2b01ba039472b4e2b9c5603848705237a46e3ba294dd07d1de6062c8015287a1c243a47f683db133548de4e2910a9e0b061478251f59e72061482d4f4d827604bc7a651ed809a03a404451eb81ae3ce2780d28b0a8249f2678ccf11edd1176ac5845d1e0130c62d08c309f1710c44e54f899f163e242a08f608cbf197c8f591f48cbf150c29f91ec807b00f40c29018834b06940d480888cbb0fa427e45d38cbe174c32e52318a8247ca911c60b0d5e4d728f2cf0721d6061480f438d871a11028f1c51b25993d4ea1986b52b1d3a9e7b38f53030a3a9a8eec0cd01e946560988f5aa16742cc8ca91329aff04d46bf51cb81b23ba28d9c5cf28ba02228ced70b087d466602983df011146560bf905aa30f06147ee51818e4604a43a895f89f7b41640c3927a816309240584fb79f6e15042a192c29f6f4ae429f92b29f5b12849ff4f599f5a061c7a945f58bea3d627d8c5a50b362b427aac24701613d460718f591efe3edc7de812f040624627a4c2470ced3a960228eba9d47091c5644e0b87a2266a1c8c3910931165e02385969c0314dc27e4df7a0d606147a44deb830a3d5a6bfc139025a3fea2ffcd7f0bfe3a8a6cac12f027a3d526bfc18503123d42687c18503124112678cf5b030a3aaa65ac04b19e132461eb899a8bff061c75245f5830e3ec2221cf6d1336400213cc61f273d007600e8deb0a82380200ecd31003a37ac6fb853d1c01007670684431bd614ec1bd85ff2ba21c1470581510c0217d42f68d7f0ce219541b98dc3003a324413c8cb503d20aa265ac72316720d6c577427980fe370c351869904da09e465a80d100465fc200ec6010bea0074a288357126932466da8dc31afe18042fa85ed2df20224648826701d6092465a82ad04f229da2ffc7230bea17b439084f707d21ff43bf444388860dcc7064443a30217fc2fa844301d610f41dc8deb0e461a8c34c85ed0e4214ec6878e0d06f236541bd91870efe19c41918321028638fa8c3ce0d06f635fc10480e70e46260c4bf86e30ef22e4422986551c161c146fb813f267d343e70683791b861a8c34c8db5067e343c4718322a30317fc2fa843d074e534c6e1835b06be1a8c34c8e0d0b060de40ea8320a2fb1c8c3928538884f17ac2fd8426a2e70964bd65165a2ca45cc10581fd233945ce8b29195040247128b2c1ff041a08248cc5159a33e07f48e3515385e60bdc8ac514f841a5fba837d1c32446195491844c78dba131a7ebd5211af13b3e2d28da292030b8c1a5890130b6256a761cee120da062c7f84eb79fae41bc0c28ece9d5f3adc0c78183031a3aba75bca23030205fc75b496f895a25ba66bd14d19ae05fc761514da0f6335c77743b3876602aa88dc1370f2d3a1688d912d1d3a104c742512d882a105c94d511ba52a3a4420c92baa23308141049156857b0f4c15e48f191e2280ea318a029117) (ReplayFast.packedGroup 6 0x146c5414c9b99363272839c62704cd3c16097813b20513b56835901f0caa416a66ac6552521117622e8cd49d7b3c1475e8181230d3af676a817f1d793c7e78f8fdd1daa06448504f1fa0e63c7c75e5073831e062c81e403d807a54c24fcd057136614644fc50678a322ada82bc997142a14744ef497d88ca25f23b2c0f10ec941468048ac702fe42cc466865520d5413e827907d2006063488a4ea19cbe3a8432a8e90a09f413c85581871fcd413e0c194aea09301cc03784fc9dcb3b947c84bd188662f42772cfcf0caa3f0a768c1811e513ae67728ed1030205fc75c4ee79dce3fdc0c590729ff34a6c7fc8edd030a3f9a7fcc18102fe3b1a13ec27d31553c167fc8ee9031641d276bd05b1f860ecc74848cd9e0a423213ec27d217502ce0598ed7119a50ea78fc18d1e3d40762e08088a0134c7c8755005a17205fc8304ffd830e062475a4fd98c5a0d7a7decffd03223bb27d0d10b1ff2063483a4f95848e43221fdc0970181029e1fd80a6975316845d444238bd617ec2114f519ea2441a7c7ca2121aa1d42158c31505613e26afe82f705e6452a640c047190117fe01c80330bfd02ce76b8fe0813702cc04d8e83a03a05fc84546a78d4e3a0c8a5820723893dfe04395dc9ef3087c7434f639ffa443c0c690789ec35a5c4b542698bd617f41344f5988e65daca3d98b484bb4cdc192425584aa09743024f558bd617f41334f51a1b6195487f4f2f8bde53e2736c5e9308535d635988a532992efe2d285a1177d2afe6ba8abe9c6f0f941d249f58c4e10a2156c1b703a100f601e8379055a00f41b997368c070c8c52983a119a5005eb8d8016855b1d9c1564555944a1102156c03d0aaa27d4ae88073010e0f841f294b706e60ab430181190db60c8c80782e71c6e53a2301c03d0aaa57441f289f50c0538de21980cf0ea1180e1b98e2a855b00f42aa837306f627d4ae894b707c2021c32384410c060ab48074e2b99a6333c191425f8caa499a12bc25f04ad26e6736925922ce491c92a91cf01be26e26b9d15523ae0bc48e249f58ece00f40a8855513ea12cc71b96e702125b84391802b2b8e60043a78755064200a46bb95d11c56021c1bd994303ee248c6b98f5512da3d441a88ead2a0a3cba7aac2811efe0bcc8af4f5192da16847a6c34d06bd3cbe360844d17ae0d345a64d73802619546b94f2d855a180c22049f5807a15543b383732e6e27d2756cadd1d4b0d3454649f5aba2597404386db0b9200a408489f506411d4601784c9072500f63a8803d09665c0c73fd6e902ed395628d851f175938de382865c9c57051c27e8087039e00a4094475186c65cdc01e875102325e2a491ce2b12463e8417a91668ea31d447ec4d8194620df23a8c03d0ea25cdc6c04e2b92460bcc1788f789c034bbc6b94d81807a1d9c1f281471e9935ce140916e9a7b182c30798c898a7330cb83496f8c165934687496d92da5e8c6294751872a001c24481470e461d444b79180994b04d46524d0f8d6e64fa491d15b1f2a0bdc9034455891605f2221c455088517d60c381851e3d00f601e8bb90e9e343c24681790ece153c0a685f502321d4c46b993512461102687c03d02f9324688f913d1c6e400487b911702620022640c04b1d492afe95c8f4b02623d8a4dcc4191ea91a9e74193208bff39fc72a45a78832002222ac0e31c55110e71580e701be38c2059d0bd02fe419a04dc6551ee502660038261190235cc6c08acb1a7900f604d87550e9e3ab401e9901266e0ca201ec7670eda026c75681530bea19341bb874f01661c8c04c8407017e02f405b95c90d4e014450b83c9060200f42468485023245ea01ed8010eaa110c01e96c72ee2401c55f80f708aa169c7b08fbc807b284c2ff803d1a1e26e407c84ca94273bc479690008b4f3d447c74443b0021d5422196c72ee2401c55f80f71eb21152221d8010b4e1d54221845d0bfe00f44cd86551c01110e66a844319211a9e75680990ece1db404d81530bea02cc3aa905706ee1d4c15496c728d117d61f0946681331d9c3b6809b0eaa3ab40a983770e9e02cc3918099017602d419386a700a2084c5098a1714960f24a5b83012666098c2f58f2f2d8e5dc426483930d5600bc24680f708aa3d647de85f51ec33d8409a8115200a1ebc7c487c70a8206827c4d1fd0406463a7acd2ef0b4e067c0ce90051eb219547c4500593361e5c08a804b0f62413c8289005209111565fe90092262433c80090e908aa080c4cd500997fa169c80484552459402687f82f721913cbe19387530881380680482f720611a9e756837701320c9c05a87670eda026c3aa81530e9e02cc700807307c20ca4354839314a5026632687670eda026c3aa8ead06ee1d4cca187230d4e084c31480990a6e0aba796c19122250266acd80c11a020264156936e8d4f026c3a9874f0eaa1db4ca187670e4619343148537055e340435383289d5b026c3a7875501663ab40b78cd3064526e66878ec51e5e26e47964f9b9f360814106918ea1635b1c5114ead81361d54756837ca0b342c40c690589d5b026c75696c70eaa41b6149831e9d5b026c3aa8a239d5a288a04dc0b3013605bc66783630fd5334e34b8cd2a00f11dc239982a8137026c1b68cf48137401c0bb814d0136576402691cd2d8e28d41fa9476a0af17c4c30409b81e2026c16882c71496))) (q (ReplayFast.packedGroup 6 0x8fc30286652fea29d4a0593a497974f8422183550c7a1a3c34b848f064a0754b3a829d0c0a199495c84370b1e50347db8bcb19214ae64e580f5074e160ca108a75a81a0d7c6d18a749b230d5431e83ff02ae1c946c894bf072a10c422080d101020e94016823f0c0a1994bfa944725721d24a13c8cf25ea509617193e5a756628c1a44d9186aa18f40ab868f0d2e1ab419281d5053a18143329425086e163ca2594470e2e507c9f2874911a6233c44192f530763642a12c9cb01ea0e9c2c1941f28430eec67e8088a83f0d7c56992df18d150760be84932b3610c4220541b8d86582c37454178d621ba29f8d59927a24dec11b872507fe5d6c31e82d70c4211cc9f8849502de227ca09d69f0ce14fc611b93f0a81b0d341af859d16995026b168670a7e34fc4a04540b91a623449ef88750af20d34178835f291e2d32a04c63d05ae124c0b7889f2d3e56ea9f8c431091e05f49f3c0bb12c94f965c0880916514f861a68b46a4a751d41a9497992f2494a6e7c71f1b9d39062db92c092a70b8c720489d913a254a9ebc6bd297d4c1611d9304a78f4bd43c58340a5834974881854324a9494e960913a8b6f4f1c29f854124a5081e10385b69d17150c74553d5846e00ba960d2b70a864b029e8c47323fa14429e6ca5315ad4f2eadb891a913b227489c853d22654ac635e94ee92f34ac44bc9134a6f71c949bd52b18a7e150495853c9a8fa21742dc53c7a20214f487f53bd8d8231146238b73176e1abc1ad82e30c2e52e29dccfaf24260bd48ba53b79dde06447ff50278bde17dc3394d49800e409c48c8d48a69718f49a59464a5ff1b0c97f53a7952e58a45a252f186b64bc29cfc0070832104c6455379988a303428e8bb6a6df001c1ca80bf084d4da6976990b05f94d9eb1492f72ae1463e8c78b44a65b4b8cbd7810726594d860b08c10a08331348208ac29ec718647b150e58e92233c97a878b21ca1d34b148ac0a1cb61c45bb50a5989a3d4c61c50418d5e3f8630c82e31ec708a43c74f239fc23d8a760cec1030e06147914ec1a08206247604fe19fc2061c0bf90a49fc33f840c190409cb7396c87280df1c69396e07180dd1cb53e6e7cd967522c94d761f48674a6b7078c155535987ca10929a8c00707ae0f2c6ef493b86ae24ea9a6c1e9063d4d2eadf8440a3834eec8e042d983e600ba169c2d305b20222998c8ef06bd1ca639a87290e652d9631e8b64a6534d5c9d253218c3e6052870d0e1163d4c1e3088676a5e30d7457748099012526295cca8f06be2e049ba943725d94a7e1ad8b8ea29b2e441ab8b389fcf2e3c62c8da315b13f6e62d8b911b462b6a7e9c183251d0a6696692bd0a82450a146c28d05321812794cf291fa606340c78ec69fa73b740c88fe69e533ca4823818b21553ace7e98eb29dcf07b418f4ed387a65e52731ca251cc53aee41183b099af3b9c66b8ed3030a3f6a66bc18102fe3aea552ccd7154a453294dcd1302fe33ea526d83d149943866268b77285230fa7cad92b228538c67188f9521c14a6652983228137026c77142bd81c20af24fec62f13f909ae354826a9b9b0f346e651cf9e3244127b0c6bf239d335e0ab8cd69ea718447a941af8ef206ba412c51b104933763078cdc99630ccc6584ccd9ec2333294ac52f2bb1431e07190c69b2b04d46ca4ff384363fca0e5c1fb039511ee1fe847a936b01244da4eff89c656025b8c63f16e13b2e35895909b9b03846e6480781ce201a3e6c6b70f9932263598c888a6718b42994a5b8dba296a759ceff1d660634765501586ae0d7a77dcefb20294a4e1af859b17014a1e86b9013030a3be2720c35b1c81335666a927c9c8339041a1524b8ff20cc2353c6af327d088e4de91e6837b4ca435341b9837a06e41115079a53e41e48f35247abf606ec843522d9f9a1bfc8345219a57a573c900520795860ad459051fd953214e2796c64b1e5947d61ed85b2a18b58742bb438b80a600bc264838b09313a0674092b71d32105494c50c38e0a555a5e5d0c52186081486c4bbf977e2f2a152c395000e0a94150979ea2834d54897d35b0b013a3609d812f204938be93c97f323bd26ae71789aa9cc3398420b841924313a068978e8108263a32897c41708324a4a873c5e90be20aa2771d14121ce19548974e2f9c5e3b8a8f7ca532ff1475e8eb80e501c647ba8ebd0e701ce44ba7e5cf8d1f9619547e05061a3aa49ac32a92569e833d0489d818520c1473ea6d94df2b3538a612282491c513e5e1a8834b169d3dee7d28f9705e23dea37dc6fb0efd1dbe3b7973aa39701440de8f8ea38b00d4a1a518f96c214745bb5187ac0e196a8c0c6090c1e19da670c3f52baa33842125005a00a44ea8bdd143217e05fc8344bcb97962f0a8b3c3511d593ec67d88676a2b7037c07091f29ceb492c20a8e74a29308140ff9148a2ab04d409d8f9c9d073a0c8734a7586be29d4ba48ad294e329c45609829150938be20b84131c5d452ec699108a247086cade4f719ee257f2708ce21030a38426fbcdf72289447e80f818723c1445e72b91eb27e9444e8048df723ca441e32a90b2a1b7035c06e8e12a19f2c7c586851d15f543265d98da316894306a4a8440a16747d48994ed79e723a440468ed6a0f3195494a4f89825a04dc8144f8587ea57da7b8cf891f0a0bc47b850758916109264ec34d150a) (q (ReplayFast.packedGroup 6 0x92c8b48ac523a138c616e8e309c6738cc79d4e59a0f606347ff4e438236617234cc6990d460c8a71ac27919464c82505ca0b063e4d04321858b088138ce79a85431dd938c61fa863d04f20b6c8cc84409c535ba47a04d91b18e419cc9846918d221a6438948ed81f263ba001c00311d932461ac93aa96af189c7979389085608e411b90d492c34b8c0e748ed8a7225e21c6c2d70c7a56ec474816f092658b4218838c91d30b5c310889f04ce4b9411b81ce8ee3401c24a46f98c425ebca04849302de0404133823902d11bbe37c86ef0d5518960e78260880b11cc482430191d253b2048c08131ed000e9e8889d0122000c18094db14c10c06048889d00062cd4530830112f21434a998c4f113a0db472083332efa59ac2e39771083e28ec31289610d7e52fc1cf84048c4b2924aff98052d7a0ca61a58b7c860322741b685b7166a1cac627889d06da0ddc4bc850b0a1a390419a8333065259ac96986bf26fe52fc2f4816f086203041cf85d1083e5fd47d88bbf11da0c04226853f1c610ca6a6f86250ee21a3c34b96c701760ca4044933719ce098c22083bb2665298619b877e94830d6c5474827a53e0d6c32fc35115150a6e34788268007000c4bc850b02ce024414d82bfa5624f3214dcc911139000e00189790a1a0244392865f189e2904163862905360afa520c65f189e227400183710b6e39045208a8727f52906001865f12f2142c482811b0d7a4f5c51883e72681282e36a890a8cbf2274001837112f2143472080910efe282c1638a412dd229841638a412dd222741b88b57058e2904325811b0d7e52fc32f8a3508620f9cc754cc583ea0c7a5abc5c7083e41b44b04a6194c22b6c1a58b9094c30c7c0ea866703ea57dc5ab95fe941740bc32f49618b6e2efc662844d246d1cae978914c8b6f16dc395853d0a7e442a32fd2d30d7e3e2ca5f4301ab0e197c1248e8b1c690afeafb843127ad000e0018c4f1c8605bc1be8355057e5ec47208ad727ae1a7c89183950b3209849fd94ed11a64f7c443962b0b020c044b0865e860319dc0ec8a9e857f0df40018c4f1c8605bc1aa80911c822b5c9eb869f22460e542cc82611fce0afc18040039c860df404883610005197e50582490cbd282e7448e330a823a4a4b0ca0b0a8638a2001d6e902de0df41aa80028cbf197c87148ed84963ec46c84003913a1dfc4bc850d1c8263cc96986bf0bd2181ca5f839508620304220802d073e52540e8807f11da1744bfa81f714c2000c7d8841f9f6e44c489e853d226d000e8b2841f0886092c00189610cbe150c5054a61949257fc530887125aa55c4c768fda94c3292472c8a610d625af4beb4e598cee6014a514e4392f2142c48289790a162274048937f0efd36467db9136998b3b0429f8a749923536c3bf424b992239641259150992309241228e4294c3298462d4bcb861a0e1a53ac18703123afa0d8c18520c5000e29f81b1224e000c80041b194ea3fac7fb8fef1fd206c409f96e494eb0f740998003273643c43fd959c94c32df49b38a48945b0cdc1be480bad3e09823f4c16f0925198e30c93068b6f1cac93a85412219164e31e83ff0c4228b2202d59b019a6222109d67b21ce566c066821331110c3619a833301110afe95c85b681830e942188081218102469f8847330961c94048861f25ce51ec0ab95c104f2603c1ca83a102de02f444e8a3b120a1254aeb930503761ab44b288bb2e1616f42cc866b141e0cd41be8355057e4b049fd80c10603238414e42bf8b6e4fec060872d06a219dc2ba887125aa55c475640c199224d6a048c09127e20b7415f973b02f2101406042bfa7e22904167872502ce5ba444e897906ee0dc433486630a1a181411f81bb063d024604893d0853b0d4433b4091913a059c0b293f108e6612c39283ff0c7a520c186829d258250749fd816f02364774048836d060102468ee8e5b258218f41ff877930961c941be83550122459c30282a1179629d47a6409186aa09b431e816702ae19349ad88cf11aa4bd43e18d9101860a841518437032e298432f86651f36164c7db82c3283e1fa4662880b04920afc04892529b2318f41ff8bcb14ea507a14ec30d27e2612c96093fb053a0db43958a87a7ca0d6c1a88a868e5749fc93b8543221d06fe31e83ff0e4a1814338823f005a06fc0dd962d1b22126a14ed3f130960c3496093fb0ef20df41aa872b22ce18f41ff8167283a5ba414e51678c0e55748b3429d8c7a0ffc39286050ce208fc14e802d037e58b41928d918d1e52fa395d4830c7a0ffc0b3941d02de046cb748d90861b520c31e83ff02ce05949f88725265e5074395816f02360db48ee83019be61994b3d90e7086e285c1f5830d06025c4a6f9c6050ce208ec6f98ca30ea14cbe9f885b72572612c9fd877902ae4cbc1be832b27c24f961ad835d15e54f869ad88d1284e21d45c08b5d17261ac43659514a6b71d24ab886cb18054cbe1b6872a99232344467887525ea324295cc51f069a0d4453f4c91992219fc9f286b317253246a128b5d275a2e4a395c37d309616dc31e83ff0ef250741b0872a97970ffc22083bb0782022451d823b26b529d631e8441265e0e9c2cc85830ce207542f882aa8e575ba408d816f06aa4feca41863d07fe059c3928d910a3e1cac39693e1179652fc1ca84310882034404083a5005a) (ReplayFast.packedGroup 6 0x8fc1d182a5326e575c26e43b780060e340608075043a4994c6c918f05c649948c7815706b62004210438d8182055c03a800307be0e341db926526f263644a9918e87bf4b8c05f862702fa0404bc043b782ae0e341cf83b707be401c48243df8efe4b321dbc101326a38a21cfd8d9231e0b8c1ad834d08410e3697197af05ae1be46738e6d039e05bc04394f2842708242c240c1a90601d68fe800300ea63ccc258c4f02ae14e436086bf0ee252fc089839504aa084cc3288d327be0304b0b8677057f0d6cbbf425596e62af44a18c32846f1ac42d2862f30ca2a24469832b110e58941be41c397da2de46098bbd18721b1c23283f11b9e216428440f58b4a3592060ca8525da2dba041cec11f7a602a03ac53927a203040b3850b00ea020c001821d01ea0afc0e140f5843a497407a86e303871dfc93440f5a20604f43608337241203d473880dd03421f243fc833103fe08148d0967522d503d6881816f2b365eb47d2845d24aa3c5c8e9803507b20114104934481831434a6781670a1a01d439280830006030420293d702de046c19b8ad705ce294c34f969f073e28c413040c18efe44fc962813d018205f474e96e901ba419448881a1086e1f2495593ef159d03063bf926902ae05bc05d84931f920e5421882550c960bdc4048de10c0501d68fe80c10c9a020c001821d24ba440c09e8075080e495407287cf08ad01d600180c10106087488181571bae1b0403a82cf06c20df491f8b35030e40d203ac21d10121abc07a8b79177a2b0c59082e30c2e08a403a40f58d86070c87240c18b261c9404180030a1a5d6c06086c12b32055c16b880901ea08dc1be83552aba2de449d8b20846f566447496c7071903d63089806818318f43bc977a810747f429c808302fa5ba40b3850b0182055c00180f5301e0afc0dfc21d0efe0f7c10e823681eb000c060808302fa5ba4285850d01ea148c0df821d076e0ddc92283dfa076061c88443b787020c7c3bf866704221af49a08a0b059a390a0dfc17d02365ba40b3850d0c7a0b3c513902f08820f7c1db94bf0d1e4a641bb81be8a47000c6568371037f08748a540f581ea06fc17dc37d14c20e0a0dfc08302fa000c0ab80c1043a03d42fc848f072a142c39281bf06120e1a109cb791586250c61c41bf86c20d5410e877f1012544435b9341117616644fe90a481eb020c0be811b02ce142c2868725020203040ab80030c7a03d41be83830a4606fc8ee8df30cca084cb3d843707d506fea5f966b0d5a08740ab87790656044c40481bf05f6181c3328a710e6226e446184130fe62d145d982e305dd148e001815702fa0404286850b02ce03d41c1877906fa18f408d87250a464774b358df304260e7cbb88a3a8a470e54089815710120bee36086af043a0cac0df860714e21cc446288c327be1fcc97682fb05c62dba07ac63d02fa046c392800306aa148c1c386750ce608842f8871703a640b418281c10ea210dc07a8a0e8e2f123c1844523843a1de411bc6c11d26148a060c0c10a71070e1ae835b15d10306a7380830a1a000c11b80c1058e192c11a83612d1a0982060c17d02365ba40ab81c301820b4416a902f10121c5c9eb877f22951c5e159848f23324e7422093412fea18ac36093bd25de488a060c15704c239b406085f9a7ae1dfc73b8383249a10641aa8bbb168a20045de41c382fa046c0ab88090e5a20a481788090e2e0acc39696e90c06070c9eb86c10efe27a4b0788ba83870b5416896e9072a123c218939d08824d04bfa80410d821dfc0e189e90bf120a61308e6d0386180c06093d70d821dfc1c1838706aa0cac45d8929125e1b1c5f640c1886211040609495005a01fc0e7480997d62ddc6268b1f0d9623f211bc63d05ae18849bd889f046e504a2fcc5f90d6643844048b7918725acc5904809aae220044698b6f27be62e22fcc5f90d5e1cb4301857910e24b54ab88717869a2de2301c34d16dd17e65bb8c4d28962c7ca2387170d662022291d04116f1020e041853889bb0c3430144219822278c5f5421d843a0d449fe421d95820d2c5bb40838e4a13fc0b780030926575c20286c110521dfc431852329ce02f421083a1074628ec9d09495179613749ee821d0106491cc1195671d7d148e0b784050efe1b043b886ad0926055c29185f906aa3a4c5bc8c4d18722254561452388621dfc360850d0e4a13fc0b781570176095432185c70a464ef4977926e8a4710c472b843b2cf2192c31588631d160acc12c8ec92ace2cd4095838129120d5418b91eb03421f1c3e4883d27de148c26d895d0e5a1b1c88b88bb229216bcb1a4ec9a1460da475f4e8b8876192c1c38b351d153afe80d948923d606843e387c90f5e20f47b685231f7e3e747af895d13cd3a2e1c183551d164024a4e8be69d17117409e81a10f8e20f4291872d222622ee5b997491635095612a844107060d84a4a4863a56a44e49318fc501ca04d417981a124521f1c59a87af0dfe417a414c00302de101436095d70926143439284ff0c9a18f4745941d080e02f4210979f0742148451d8863107a4c140dd88290f8e52544b2845711765c2c2de919902563afc87f8ec903413afe9fd8a871d271b0c8724e8b8e4a02fc05d937b2eb610c44b2478f8d6e0b8c3c74e89b0520d7a12ac0f104aa0fea72dc25927b92b1610695cc8497)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e400c8007072a108c3528703029a13dc5188d4e837b013466640999ebe1c0c3858709013234dc2f985eb0cda383c6f78e050a825a4204cc70302a61a6c384869300321c2c27b96b10eca09a40038dbd1c1e32545658d54803302642b78c87000e0e5404c86a50e06315c63f8705037a101ca9e801919be16d4003856b0ada139c48c84a71bbe33b46a44c87a6de074263fc38718af1c0c0a98099000e0e5421386a502de139c08c88391935081e34d85f30bd615ac34986731ed21c3a04cc6a50ade02640e890711eaa046405a8a1a81331c0c62b87050e1215ac2b684e7094e17ac35d877b0dc617f413182071a9e02649cf8c871eda31fcc984f6d8e061a949d18d5b9ab633326a7cf750e05081e68f8007007234bc7018d9327a637646a7813b0096081a64dc129193531fe122824918fd315e62b869b0d261c3c2f585fd1eee099c7b68c669eef1c0c62b869b0d261c3cb5885eb0bfa098c7bad59b1999315e62b87029bab001c1e583d31ba93d7e279870298cf17f42f58265000e0e546334ea384d23d7c0034c87800e321c6a28ea31b713db62b795a29a3f0a4469580e71a3d3da610d94dc9ebf345c6928c7d159634d2637c64b18dd3d469ae84fc9e9b18cc7eb4d838afa271a502c6c1140a16745044c6798ce360c33b4f4b8a625ba2671c07300e2652266fcce31a4204c466f4ce3825e04ec6714e5988e64f3c72c4f498c2e55725c2d27d0a864a12330c66117093d06098813b20053cee2e38091141e391a78cc13b1e313b762648494905320a48ac439f873e06240c18edc9e3304c409f8ffa9e1b3c3487b4f11a51249fc37292109d733c4478c8fd11fe102ce0598eb908263af2797d2ef30393c9693492630a7a496a766cfd5030a3b3278cc18703063f52788d0fb205605fc84a4ed982863b6212fc25f23a5172e2e592849de33c44815818b2129055627481549ddb2efc22686f69dbf0984c3a826684bf097c92a4ed9825200a4084963e9d9f1e7cb3a44c7878a131a764c6c32c621baa760c6232b853afe7c491949013436c4048e389d6b18dc1424ea98be250626cbc6d309ce365a6cac58b2f112b26935916d24921bf45644d7f827e04dc7d148939126497a422cd95108924367a88fed05e62ff2422cd7f108a04cc7a548019002162c4864e9da2561b948984e93a1c61b948744e8ba47a481437292429ceb3b7c32a8ef089df16fcbcc44ed89de13b404445bf8b7e4072738d1531eea0bc47c94e6b8b42169459149b587b24cf206cc0d91369396623984948e0f07f43834251839218541284cf7889a33da4d2d3a517e9224e92b8543220917569d689a5115e175444949019202368a72bc4d1088d390e2d08df89c531c6c70cc637044e4db2705c6c30d5e267a6f9c5a1093e226c6fc4deb867a0ce49ec80889bc3182486246358aca18d46544dd7805a0f1a6cbc6bd0e250b6636f97f52e120f0416c44298c3e10a26bac6af0d6e31d26b2cecf0b4a24061aa8900849f183c15a8227049d341ea4f97de8a0f19ec28346d192da5e9a2e0c643077616fcbf541ed8da217040f641eb83d61704bcc49ed8b7627b22f1c6c30d962d6a283c6870d021a242f1850699cf0b8c6ba42ed90ea1acc30485a505da331a505c56314150d166cb834488cf159c23388a699b3190cbcc4cd590ba231cab44c0f8d6e33625e5c6bf297d2b3e2d2955493c70b8c4f145e38e3e178a53ac6cb0c225992538d4330e62186433b4a618b42488a50bc60b0d5e18bcb324a0b8d6e3dda4f6c3bb2fe927a606d979493734bdc648495389f213dc51a41ed83da5c22497ce7524b11cb639691c8925328943a84911a9ae633a37bc6c125de1bda2fcccd523c10e4625393710721070e2fc81c3222123f6722929891771b6c1b1837f064208444f64863811a341a422cd951afe3da2414c1ff0412466a404d0db01aa3bca400c3e32dd638fa3f7c219063d1f3e01a80331c311e96104820b2419095612a8fa0821f043c83b910d031a3fea3cfc2352d191dc6104963c8e5b21148b18f491cd50b0606f893d04921e943f782c08e2f037c10486648df33f4c8a1466785e648ca332c2490f3e24f2301ca17210d17de2f785f70ce1029e11e80a68bf3070c72c45cba4fa14f49454593863e172c48d458587ce38fa291ca75323d143613a81fd2d1d10862108183181d108685381891db1070e0e1842089bb0b3c81744219c163f8a1efce6d2b750e7e83e8ef3031e445212ac255030605fc81e4255a142061c7ee41c3830605fc82141bf830205fc75a410faa063f7a060d28f030e41a203acdeb1d51000e38181bf00ea000c0bc81772dd23d8455240038182000c0df98f3021e0404c9a96e902de044c9718157189e1b04c25807529b64b4c9c0860703a2070c12a862f30ca234c46792f5076e08dc1cf8f40876f2dbcc2a8676873f0d541b893a70dfa5d9433b410fb056043c9bf438d899253bc01742a59e4a410c0c29110837f01d41529105037e426c1c68176854b0a94001821c854b06fc0bb8075054a426c882838dadd205fc81b42a5837e01d415281772dd24012152c00300ea06fcaf68179017e463c1a69361073d06fe001838d043a01d488283b701820f7cc158107043a36d40ab82a50ee21af40df43df82025ba4c9a8f18854b4b8cc0795c104f2510404b816f017a) (ReplayFast.packedGroup 6 0x3ea24b5c0071a0123ce00388f292af001c4ab4963800e5e7a48cc00712c5232e003988a9157001cadb488f800e32aa43fc00715ad21460038c709023001c40844b5800e12d241cc00726491ff6003975a8feb001cb89478f800e57023b2c0071df90c2600383088deb001c37a470f800e56d2381c0072b891aee00388aa8d57001c99d44ab800e12aa302c0070c091a9600386aa8d37182cc6546938c32185c550466d845a51d2332c6191c5117f64c993f48bf719e4c3745f38d5e29d22f5d6e91445176e319859d2ca517661ad835d15e116d616793648ae721fcc1b44478d5e61bc4618875118a221c305844713b214ccbd497df009207f422885728b2f341c2b7c6c50add15f6829835e8ae704fc4da4571a25e4e9203ac0751ed515be31698668adb15942d08ce68ad7572c1af44dfa02a2cca254cb3d06ae2e52253c0072795117e36186e8888b1b0c4ba4421888a108483d818f1ddd111621091108857075458e439f86aa0e7a213c51919ed108e1a6878e882b1aa452642ad8042398a155c32b1d7d09ae34e826a83d719140f542918a3a4d5c9c9867907e21a0cc0d850084cb0994c0b4269855a2aba133c6b91e8d09962ed85d884271b342544207879e165a0e6ce4523dd045e0b6888e813304ec10940198c32232a004c3cf09bd001e34985eb0bf6001c1ca800900320264352811702d605c43a093a3085606f200cc1cd003200242f985eb0ffa19b20e6c85117d2006408b80990012001c1ca856f08461a940b896c5273e64c40e88f9704cd006600481170d4a05c49cf8007072a17ec2f5809900321c0c00486a502e210ac34987412d8a2fa435d821b1b12045cc988f973059045e0048703039a380c103864d1c0a1a940b58171022e3432103c1cd1c06002400383950bf617ac35281710856323422284151bcd073600480190ad6171c6c483e90c9a35f4b8786a51b2605ac0b88daf1a1a1c5c646411786f632346d78d7d022e037c33240998356002600c8007072a15ac2b78207001201c4028805319c6026469791971a6a282450f9363039a5b2c521851f26de268204cc0090b6a0064671805300a2010c0388207000e0e542b5856f04ca281404c8407084e4dbc65c81cd033a352204cc09900120994026804f000e129c20c826918f6061463c42698012026410386a500de01b40388073254205bcb6593a3037902660048207003215c404c849d20910996004801919c6013c67c804d030a32da04cc01919c6014c9a8804f0b6a01440218007007233cc6b38dd91c0604bc10083890afa3aec3c44009800e0e54004953d143604643524009840e026413285990be617ac134939f088a1c3c336867106ee5694751939f000e0f5c14885411906322c6c7813b001109a62b7856d040e026413286a5023200bc5f48599000e17ac3499683107202d43a082691b220aac6958d2508263e5a155c5411a12060465742698ade074434985eb0e820874134970c84cb1c0c352814d0132081c00c80070bfa17ac2b5856f0ada0aac69a8d2b1b121a6c1f486bb1c7e0f4c2098d1f2e1e07e410d8d1b1a42345c0248be9023200bc22f8c7d31320994007832f1539117e10385eb0d2602d43a087f532610aae3528007072a15bc2b68291055650546f684130a820464017845f19265c74419845888bf17ac34980b50e8208746dc42ab85221a940a68019000e15ac6c485c70d360fa435d8e3f2e1e07e410d811905564e7c22f85411bd2358c6c78c8b2d2e012409d876488bf17f42f582650032001c360899517662a5cbc7832f039228046a542ab8ade15b40178be90be617ac33985fd0d2620e405a874105561dac22f85411b2235ec6a582451b4d117e22f86930bd61d04003856b043a5c348c790cf21c235142b980308ecb37540074099800e1c0c352814d0132380c1eb856f0ada379c08c802f011637fcb4b8dd907125784646883912d51c3e00c86c10ad62ecc2ce8bb4813334bc1488019000e0e542b58d890b8e1a6c1f486bb0c9a5c3c71f81f90436364c09d870f04f20262387c00707a6379a04ccd67009235f400380392782521c12097ed2b36026235dc0192d5515c66a3801919c6014c028804f0ad6380c6b38dd91982360a253c0190ad626bc4d0859d1339081e381856b0ada081c27184a6840f15c43878007072a108c38185f30bf617ac1038d351a56104c222866d0a9e10f2222c0190ad62efc5e096bd1791081eb5a82910ae21c3c00387030a9e081c29d85f30bd619b40038395282a108c00c856b1c1e37bc5df8019000e15ac20986bb17822f2441a96bd103611146ef45718e0600646c485708e1f1c0c6ff854f1c091aee20984608d370064a9c4571803217cc2f5856b0b8e639433942679ba2006400383950ad663a41348db9177e2f020ded05713f24fcc28f899080331c0c0de8018840f104c6f7401980321a6c34987030e1e3d7c5f485eb0e0600642fe856f0eca081c38283730ae21a940b8826703a115c600c85eb0bfa098c27386a51cde05c42b88db2840f001c1ca84230bd61aec00c85fd040e098c35281711c0a4e7c47899308ecb1c0c385870900321a94b58817118cd1c3e47b876506f61c3a3b2c375003115c60038e09191e2b2c6a840999afa359c13b8cb280330264665801884d3001c6a285711b71006635287031ab6)) (q (ReplayFast.packedGroup 6 0x48041ce91e902e2397c04793350fea479c1c492c323e521363e4832d109929461068cb492c705ac7c848cd882e1164bfb811487f756c498b42a182da397a0fdd15b2e7d017e0cd805f23ca48048f98a0917422e6c8ff923103f6068472f87cb082e6142111c02d2d3d07ee02f901f2402066c8f2911f119a361407491cd2d8e05bc219843705460a847c891e9233629440fd915704ae0fec20389630445294602f901f033623348f2816f1f2203e490091f314122e8402398ee94130f3480c405f80be480225dc7f523cd017e5ce91f917662e748fc8b9f093a12f48f484bb211a28247c8803517420f3c0258b9b27ea2e745cf849d00be47e2504c04b173605bc72f91ff0066037429f805f166112ee5ce91f9173e12f48f483cf009612ec24e8b9b1b0a060c8f08307174a29447c88a09091e47fc8f3853f00722e8499e4a51a3f229445d9c54323e529468fc8b9b14a247ca5d2c31710512946072803514a12e7eb748b9f025205148e38f9117470bcc8ec4b9f973a47e45cd8107211a06040c18f0723c22e8421b91f323d20f640258307238e03fc7c880f700521e5c0fc81cf22312e765ce8b9f240247848e397032dce423407b80ff062e06047c8919b10523c1c0248ba1086e47cc8f483cd22352e8607291f2973f2e7418391e0973b060c846970324012e6e6c2813d027604bc09a91f9238e407c7c88b99add20c3c181848d095a1a925a0c221141d2cc61e78207267a407c24e96e8898b049437084e90989171629e92c88b870e8c212455f94622d5a261c777098619d427587771662130e29585c3098617140d284eb0eee157a261c4eb0a56130a598c71506ea1582597c4e709492cb608d8154965331142688a48964b13d42788a268eaf191cbd0875731c52c8e297803d0ab52bf6297855c95ef10bc465463b8b42166c5bf43c7a7b2524c513428d8ec659a431d867327b650bc9c78723085e0f1c302828d004e00b411f94491bd52a4ea21899c94c329841a8834d150529865b5834b156d093630c843d2ea20932261c04f09852916a6f867693eb18b4530483f85be313c4fa8a45107e2a4c2d298f3314e2a5c864835b16892a4e35f98a70e762eda522c2df189e27d452286bf31e61cec54d92df169529164fa84d10d964e4c46888752c9e63cc33b86b30dce2d1c2cc8bbf26ce572c57e49f58d9626b44d486bf31e61cec54e8a4917864e4c4c5d52f169920fec538bb285b35fd402982d885bf0b7c41f8ba30eea261e41f93811745225641f9943174520fe41f8b9f0c162d044fa8ba505be60a44db8af6907f27d45d282df0ed264ca16fc8953286225416f984b173d0b7e5ce8ba516820d6c44a8c4f17422e6cc3288cf25ea234443a88d3110e1b0c4c589870b4a0b7cb2594172c1e588441f83d309ae082407398552d1d20fe66e883e912b2e8c44a8ba513eb2d04477c35b0e9b0d34477874d117a233c974489597462e6c08186db06c62e7c5a0834d0f6a22f49c3930d0a06607c5cc45038a36140a41fd8f315251f5e9d295fe8adb1b142b6452d90ba1e34423969d0a8e05fc9cc445586ee0dd4851443d8c321cc21a0c6df2e1106b65a38b512c9e2d3207ac34107ea06b407a8425087a14b422a877b107d115607a8425035611542b0452d8a5e14b43b694d127da4dc221ec0f51d820d0457940f5835613ecacc843d0eea1db43bd81ad0fae2ca459b8b3f14f62c2459d80f530c5215e9799405159d20fe41f8aea8faf10f4acc876d0ef606b41a087d7107f2bbc57a8c8915e110a621496bd165a1694597443dad8e4a54acc81ab0e7e06b41a08561099a13cc21e87d715ea2bc4b278aee8faf198c5958b250cee2c9c3178a44887b2ca459b8b3b2c9e2cfa214cb271cd62c921a0d2fb07ea0d0421e8229035a5c845948b15166e10a41a5827b0a5e4a5459d852d2d8e0e9c21283952c2e21c441f930d0ade4b5cbed8b3088532c5459b8b3f02c218bc9f2834b10ae4a0c96d86c92a3906b61fa84290efa06b221ec3412b32536c53d41ad87ea187c31e94bb228e598c07887d709ea06b42b04341887a0d041fa89f5112a10a413c96c7072a5104c67852b26e252f4595959914fa0d3cbe48f5293eb10f41a089f51606566453e4b0382c2182c537c229084527d6a5e8340912b1cac5928161112a566453b443d86820fd4323827b0a5e4a5421e96c7074e27d42128429072a29bc5818b2502c25f6444a4b0384520d3c5818b2702c23d4c44a859b06aa578c5974b038d5e29c446288bd27be220c98696170ade2c8cbed92d694df29dc33b8a790b4a0d347a94341a5f60fd41a09295176a5b1c1a789f514dd0d0697d8b1717d22c4431e83f508525b1ca1f852b16061b2c1ad8749119e4bd43c5834117a12fa61ad862f00322f46acc8a6e976b4bec58783f504f64a5458996c7084a10a41ca8eaf162108e611c93d4856328241584b1d8d5e595237cc6f9217d2b5e167939106c207d487346618cc245ea565c6170c222f02512c69706410efe51283bf005d2abe2cc85a12c8d29d6306861b15b529363188a1f845a54ec3448ca88cc352547ca42c584120b141984007800e198250dc0072ffd282600397288ddf001c3774a05800e4d2a4fcc00726f51bce00386f2936b001c996428d800e0a324cec0072e5926560038bd084af001c12b4975800e) (q (ReplayFast.packedGroup 6 0x22520d8c44d0a6662744e3415f934e27aca3789cc818f00ec13b4051807600840d880c700021dac50a86e300de01b4028804d00e201cc527877f28ba1d543a991b31486057c2d08f37236a49ec13f87a284ef1dac00041b1818e297c3b3804282bf014c026844d28d226ca021c001007700ec02187750efa293a021c77b00761ea4010852b00e223642bd83a90ef601cc32685cf00764e9446988871106154c2a7853b30fa5f842d080432f52174c306860913860f34027815f01b61164419883d0a4a06c489e404380a6014402682b318de010c0af82770eea24fa0afc04d009e3b142508f3c80871dd44eb403b804223641d4877b274a234443a88d3110e220c364857b0aa6153c29d805300a2010c026804f00e201cc0af864d0c16173c294852b05ca1abcc3e97df0b425ea478c86e70566431c63783ab079e247446e8e3d00750eae35788750d921684bef86330e36285c175849e85cb4e9446993df13e20a444d79599121215fc514415f804223641d493a502be14a429589cd137652ec9ab898c82bf008446c83a90c66057c4a785290efa27aa0afc0210a5223641d4815f07da4e94467878b00a60134c6789a72b324bcc481415f804223641d4877b274a233c9b588d10d921c6c2b285530a7614bc4d786af1322236c021804d009e1194b3881570ee2057c0ad8ebd0756115c41a954105ca1e12297c053009a52ecacc8f851206199449a43a98ef600841d4852f13890ea63b68021075214ac4ed43a9804223643be8a630d5e295c2d086c50c1618b446f80710af601cc2e785530a9e14ec021804d009e251c195836d06ee5e0c2cb963520ba284c22e81fd0752134c9fa4947930239144a383552e92261246cc77d0ef600844b188d8938b1dd4535496380a60144321972a91b314bc3ba8a43147e291c3618a390c5e1abc30594012cc91ea63ba8a5e8f47260449f42378c1208da3cfc6392e551dc6029804d009e335a3b1c6c32c8659f23a3d0f5204a05fc84847418c760d7a39ec52d118d1cb62cc8b2e8c0b0fd431386048c3f2e3c1a58ad8880b000c0b584048bd717ac0bb428d8c3e1af43b186cf0e460fd41468a048e1f515428e8cd48e0f216c4698a1d0a011bde18d8b9e8cb304ec30ec0e31c7917d691b85f5138917beb9d816b09251556104820d0cb1137ec5381ac895741140c58f2688532e1488a43a5a22a3b4485543298002155213ad3bf27d5095629e8254835b650c35f872104ea12cc25584af0f4606b40bc4091a6e655640488e3e835b1afca6f94db0e8217a42f784412b36139c27484e5099a1874000873d06f60dcc1bc80eb011205ec2458ee7159a171c9a681ad06523ec477684291cf10ca62e38a492bfe1cacc02859d06521cb20d6c3a50e56137c36081ad11b2481c1ad964f16dd137e0d6844d20b106b60d6835b06ae2c021d2c72d0e8e485213ad9430d7e52c43d4817929e2046408d847129b610c43a0861d0bde17a4a6f873d0e4211040758379189e0dec1b98963097e1c3c3cf932b26e603442e3802701160e941e4827514921cac7888a090dee6014125853d1cf109d62e3916514a210a426f8275049646e48fb8dc71d2909d68b28d7301ce09d48d291bd1c9e092429e8417152d09d613a87071cce457c90682452c791c1e13a813f0e0e45bc72482490ee1137e8da8e8f244a47c48c492b301be04fc383442988520d741ab863b09bd29462e38a5124f639e47d84a518b8e3bb4504d21522ee0bc492149638d7e52c4a6d84310b9b11c42e647a9a9b610c43d1c6bf0e823d844e5479f8be217a437a870f0562439cacd837b02f10f0e9d8873087670be4b0441f18dc24ebc0fa92d10c8a07c411e83c314b6294c093956a814f033c05b80a685430f3c9ff41fb8dc60cc2056c1ff1b19017e1ec813f0f25003e02f87a10f7a003a02fc2a1211a017c87583b302e2397c04791ff03f647ca007c2a1211a017c87583b302e2397c047803323fe003c98e80eb0292407c0c691e106d6471c0989201009a011c21b91f322b647a450484172dfa02b48fc87a10f2a453c0fc8b9a87673e4402f90eb001e0a8480f908d031a1ea48f042a1a402017c875800f203e0a848f4879f23fe0ecc783804d01d605b472f91f322b605ac1e684171f2204b446695d3133614f48f381f923f20544b9743b380be43ac4b1805f21d6003c80f81912632471c09891ff0f3e0a848f481150f6605b43d1803500be43ac007901f0262397c04680d50f760eccb8b8a51080e090447891e71fe6480a3cfc05f0f3e43aa150c05f21d61e7c02f90eb054247fc02f90eb086e3c1c0b58f9100be43ac007901f025a0fec8f94b9f8626223a5cdc08907d2480a2c5c3e31b2a162c6eb4b31827a626a3cfc00f203e03f407c89632119003e8f9879f001e3e443d4c19b10e62e8c8e3479f801e1e7c7c891d906fe0c2c84691e1034e3614900818f1e0e1ea4b438025036e034487389188f530bdc8ab479f801e3e448ec879f05e6471a3cfc8e31e0e05b472f91ff262e1e743d4808d01c20c2c98c919b04fe032225dc2611cda1e7a007cb31001e0c4c1bf400f9662471c6c280ff02862e6c99a8171111e0c5c72f91f923fe466c41480490976456c00744bb87b247ca007c13f1b0a003c25d4b9d81aa00cc9fc931697370dfc598c0ff028636140b5908d0606) (ReplayFast.packedGroup 6 0x15a42b385650c06329c03280f7020e03fc6828cc9012604dc3c18d870faa0c2c095c1df1ab901960328063025631dc2b485670aca59742169335093a36841d8882b0fb2077c367460380ca018c0958c770ace159407586032cba10b499a849d1b420ec441587d90c861b3e6ae830b062a361c44781371991180e0328063025615a42b385650056049c80580ff04da332409b8d8706160c3c6ae81dd0fb620b41d78da107c22d0430146438ad215940ef46239f5e3d740c68f568bf75b74737457d91ea228466e4533918a234c2fd93928a53389470981851c711416af9823d0ee100661ad8018898f572c36f977d198a4e0c0428b870d5604a223dd6bd18d511e63c396c886730e54976406f80de3ccc2a08eea851b61541ad91c084f7550c3b0827b051a4c4c5c9427b8dc60a3413d87612a850a364db828d067263745aa4339aa861dac28f828d0c2e0ce422698dd06ca4c4c5ad86af29f614cc46288c3117a0d7c4178875270e578c29a8b5307e251acc7a85050152055c460877086730a34c6e8b58851b0ce4989849d11ae1adc1464339aa861dac4db946f11ae2d845b3823989a253ec28f8238851b2d6ca368b6884f726dc46b8b6b17262ddcc6e8b5d11f6040c5c74239b152231a0d6c23915ce06b446b8af4847306b457a809f15ca09ec0628ae909a21b1cca18af315d6146c39e9920835b09ec359809f15ca031457484d1035a2b9cb338af3309608e457741ad84f61acc1468aef067206b41af4339818a2ba404f8ae504f620cc2ce8aea851b0314574809f15ca09ec2688239ac9e2baa0d6d84b15e60314574809f15ca09ec35983ff2e7605940b382d90b324eb414688ae81eb146c39440c581ea1db43be877515ea031457940f5b25214a4573809f15ca09ec07a8ae3270251bc57940c595de0ce413d409f813e2bd411c994315e5027e11c8af33096027c11c98a715e5027e577809f04f603144699864818b08e4579827b0b422ba4443962b29b62b8a04fcae904f62bbc11c8af30e4212741af97dd0dba11e432183c526e6166410a986511a6221cb1584710d7e2b8c35296230c460fd406291cb102206b404f427d8a6e100211cc27d15d208e4577860b04f61abc23892fd15ce146c39788c5118622f4441887525aa619457a853708f62d247ec447b8db214dc5a4857c888f111ca6a835e84fb09ec13e823915de0ce66448aea84fb636c57a423984722ba4295823915d206ac3be9396847308e4c3b8af484732bac13d86c30d5e09f457394cd08c6146c24e9921118a230c45e93df10ea4b549d2835f2fba4dcc2cc93370dce2384aaa84cd072a29b4263847b0c420b5c093823904c509f613e88cf051b1e2c13d94fb15c64bcca738a6c84fb11e4b20427b95e224dc578827d15de1af46278af30c1609ec57a8ae9051a231445e93df110e4b549c99863274a19e4572835f2fba139c2388b4908f24dcc1e28599098e2b9cb158aeb024e049428d857511e65bdc6ed428d8d6e4bcc00d947314da146c57194e715cd09f65788ae904fa313c5798aeb0d6a0cdc36a877904f62bd435e83c72c8a51941af937715c509f61aa83370daa1de46e986bd288a2a4cb228339121509ee694876712122b8c36786470eb20a34577803d12062b9c13d8ae915ca1c8c35e896915261cfc579851b123a22f49c3969d02ae0dac13e491d84f62ba44818ae715e664845754909851a2bbc4818ae704f62ba4572860d0a3251f442e88c7189e23ac579428d95ca0a34571890315ce2bac6278dfb15e5240e29a934291ef26e43d1451584c20c9c0b6851491bf5ee40bc48dd86b653b23f7c20f0fdd236e9728261041e0c7a46cc539097a633a44ac6c90f991cde31c8736906b6064345835b2a1120ce9d6958527491f5e35b89488f531acc3618c488f4718dcac64771a5a25dcc1e084408bab146c35785d4880b08b4211400180021012146c001051907c600081f0878f00041e3476f80022c922afc0010abd08e60008238877f00041df475380023b72277c00109dd16fe00085be89db000427647518002254a393c00112510e36000838c8ccb000471a40038002000a186c0010619173e0008b568b2f00044da42d380020b4a20ac0010829154e000876e8a5f00043a8452580023e3a287c0011b01069600081a4835f00040d744c980023342258c0011c2d12060008ca288fb0004b3b4459800223da22bc001096111060008a52884f000428743ed800212021d5c0012df10ea60008a3a867b00049ce42e5800211f213bc001146906f60008a3082bf0004517414b8002289a063c001144102b600084c8811300040a5402f800200ba039c001011101c6000833c80df14fc29e8ee880db4a042a1927880d73c0488a40538c5e461a028c74330c61f5a027c609261501360d691fc80874c243a2402182d65cea00bc131015900060218001009e013401081ab1f2a14a40268021009e06ac038806f00e63fe4036801680870084a98403b8a7a148a010c03b0042014c026804f00a2031c0af80430eaa1d4c3b386c100d627c429b844113a60fd44d7844d084e066c2fa406b80a6013403541b18f16006a0afca490ece0002028c0510076008406387270dc61dfc3a986af00a6013429a853708820fd40de815f30de231c3c681b1132e277ca3789be836351740d889a11cae)))) (q (q (ReplayFast.packedGroup 6 0x18c0ef8ce480ff016c691806319ca05fc682405b831236740a28da907ca018c672804700b615a42b381510396341407e808b190a00cc04787810f5a024c65380eb00e601fcad78cc88127018c0c58ce480ff159c2b4806319ca072c68280fd011632140198047011e1e0c3ea8da501c206246ce81451b520f9402d807f03f21e4409583db1b6d022e04581711991022e0a28da900c633940e58d0501fa011c02d85690ace00d423c808b0126329c0ee849d1b6206246ce83e508fa03bc2a88f7f23fa4c4c06841dd80c63394023805b0ad203f401a856708f2024c65381150f5a208c2b28db1086e0ed20e5c201028a36a40c48d9d1b5a018c672816b199203e40a883e51b4a011c02d85690aca03841fd8115194e1eb407596730fa601cc13681f903ba1e5c6ae83db0b0a36da0a2c06319ca072c691814501f203f43018cc8828b36940e58d2303c2085468281451992016c0b68c851b5a03841ec853d119908560318ce5031a366c1b98dba828b36b410a83d900b614f40a28710842b00d40198643199107860e58d231b4a018c67281e1194e062c6828dad00b605ac66483fb040305b464241e1843236c20e5cda507b208046648db1006a018c67281850396329c41681e1042908066d2806319ca05fc6828dad02de0804642421980c633942508215886e3682100c54301ca0f6401984172e8e072a0f0c5670aca12841d841899b4a06242b38563255106260c483d31b49077e0c28ca6825715a42b2814d1c7e04aa0c4c1891a46208401c81cb80c63394023805b02fe06140c38d05194e366c6568d7101c601a410481fd1b0e0c146ae418990421edc0318ce503121bfc6644189902e00e40a2c06319ca011c2b4856702e205ac6428d05011e03f43c040d389163322032c09513a9018e0328d5d042a05141838d9b03c2367403181f9040207f46db8d71067a03cc07681891a45018e10f8cc9006a07846ce8215028a01946ae804900c636a402d85690ace15940ef87db0fb220b40e582191b4a0f643c980d323320eba0c4c189194d072e0318da903960f646d241cb8ad215940328d5d03be1f543e885631a86072c10a821f0fb621943ec8cc9006a07846ce81450092016c3c980d3090236dc2d882bb0d9d087e0f08d9d042a0c3c1818c770fe9078610a83071b3605140328d5d00c636a42b485670aca158c1ea821f199203fc15e820103fa36dc6b8839b103e205c3ec882303c209fc6538f7907c636841d8849d0251087e0318da907aa08541838d9b00ca357402d85690aca120c40f88210fb21edc0ef81e103fa09b413f8d71194e03b4a4a8728842b01946ae80631b5215a42b28d8703fe077c3ea8819043e08546ce421f9b0e01946ae81ff0ad215940ef87d5043e332417a8d4300c636a43ed88650b6636dc3d793e900b658bcb4f8241005a58b420380bf022a321400580ae843f018c6d48d870ad215940328d5d03fe077c3ed88650b6636dc3e987c50faa4fa40a082bd1b3a0f9c6d6873f1a4605ac0b88d05190a00cc3ac821f043635c4ca78d428eb315a42b280651aba07fc0ef87d90092018c6d4807301a6017c6d2473f80b614fc64c81a11ae2034c244c21f06790af62b4856500ca35740ef87d51032018c6d482158ace158c6f24065a66e018c6d4830b1b0e158c2b38315063a31dc24487f51b3a0f541cd881f10c216cc6db8819104200e40a083171b36016c6a18205057a348c10a80d300d2012c0328da1097a36c210ac215141e36846d2804b12550af602d8171190a0af46d24489861612222d9c5650ac61b9410683dd0b650ebe1d78da0891333244088d868907159c2b1839a876b0ed46d040658306559c682406380c6332463b85690aca0194691873f0912120c4558d870f3a0bd46a1882b03be1d646ae98b71b6d20ae3ea87af2e0e3414b818db08e7f01946918063199215a42b285631b3a22841858d5d0e7e20aa450cd9d00ca348c0318cc90ad215942b18d870f3a20446ae882b83be1f543d788192e0e24c46828da1096e5bea408d33705ea350a3cec1ff040a357499b8d428e7f07f4367cd7106ee36ea032c063199231dc3678db70e7e20840328d9d0912120c408473f8d9e36dc0318cc918ee1edc3ce8d0519d612b439f8d9d091220460db88ab1a860bd46c3473f820e10b46d08ceb093a159c2b28065079630d2367c73f00c633243ac8d9d00ca205c41087b70f3a208c68286cf19d51e7602d95ae8eb331dc2b485650912120c4558d87041a077c6ae8315063a1a9239fc0631992016c63b87d50fb61ebc40c882d00ca367424484831156361c17a8d43036e36dc3678ceb0e5356bc68246cf8ace159424e84b71b420f441d841b787ca1164b4f962f043600b40db847d20e658b2032c5670ac64aa46d240638d9e018c6c38c7703fe01946ae46cf81fe31dc2b485650ac6122c6ce80651aba077c3ea8819126210b46d04065862a0c74447406398ee2e6202dcc7700b6348c09a813d027604bc6648da91b0e2e64672405b80ba018c2b4856500b636a409c8133027e33246728d8702d60c0c185830f1a0a35740ef87d527d231dc0b88dad190a023cb8b87f51b39016e0328ce5025a332402e805b00ae15a42b3816b02e236b46828c8501fa023c3c0879d2e2e122c6ce464382e23212301c16b1a09019602d805700c6) (q (ReplayFast.packedGroup 6 0x19c27086e300c64424070920f304608240ff91d9234e10bc2c588010516001a070c1f901c249bc105813881c3053c069903b00d23eac07c812d07c6496c21b83ab01f5018e0cd803524c6034c81d84a124a204249364035a4da496c069903b00d23eac07c812d00c6038401a967302da03ee78e8e7707f649a201ac0e100c6496c069903b00d23eac07c812d006a44248a58187205e49140078437022a49443d988e503fa08248d38305241d0386069903b213e03840bf910881c3427c031925b01a640ec0348fab01f204b4023818b031a3c7492296c706de0dac73b8437001e483c0709251041256b2031d25b01a640ec0348fab01f204b402380fb023e427c0c5818d1e3a49141b7836b0546003c41480e70f2e04541e480630f65047e07d816d1cee49a4069903b00d23eac07c812d022a1ecc40e925b01c2054402383fb1e3a03ac21b9251079a24943cb924d03f20f9403940fba4b6034c8a580d3207601a47d5910901ca09b407c812d008e04543d987af030e1fb43e3924503420a5c151800f234e07f4c778453058503be3b2816880c7034c81d80691f5604b401a8047241e508c031800f01ce08249cd96df07b649340db926e8127034c81d80691f5603e409681150f5a1ee4c9e4069a4b603bc03480eb1e3a057c84f80d3031640ea034c09302be427c03480ef02e2122c73b924d084a3a1404780e107a65d044c393e901de05c473b80330292034c81d8047023e06343c8924503f20dbc1b58073001e0fa43d24093a4c60f64069903b0266057c84f80ef0292011c9348f2501f639dc019841701c25cf43d087a727de1e5441d81f908c201cc26d84e1094216bc92883e324dd01a6077816b24da034c81d909f00d249440c5821880d3034c04983a7136201a4a58409380d24934077926924da12bc928816b02e2427c73b808f083204ac049971680d3122c07d8e77093a498c069903b1e4a057c84f818d00d249120afc16b01dd01a607781890066034c81d8133008e136c1b7836b10a6456c0af806881f705c4077c0ef01f5042621b914a81f739dc93480fb24c605e4884853f0066034c81d812f008e36fc0c3914b248a32b492d800f07b219649078109249a123c243830882130374b9840fba4d2442407d854124b503ee73b848b249a121424681790066034c81d9109008e36fc0c3914b248a32b492d800f07a61964184920e81df4424069903b02de05fc84f40d580c2017426d40d3a4da072c06980d501de154425996e70052042445d91fc81df03bc07d8145825639da06dc0db24b503ee0e580d3241e03bc0b88fab01f6476472d82f522e103ee073925a81df498c0e581451cee05c406a909f1f5603ec069920f027e03bc928804b079e1e5c104820523b2396c8b840ef81aa427c07d81cb01de034c907813f028610dc0c496790f2e07e41068a0f24dd0516069920f24c604fc0e5814303ba494425e8189073a5ba407b8fab028a057c3cb41dd81a6483c931813f079e00cc02581df27361ecc06a909f2b5e3eacb74849d03b9077e069815e83bb498c1e7804b0066483c09f8f2526790356069920f039633acb81816b093a35fc0b68e7711c63c7406a926924c6496c792841708b5034e0e5836b248a077478e80d3031e427a09cc37523b1034e0ee8f1d039633acb81816b02da12f418592631f5649448d38139079e39dc06a87cf06ea0ccc069800f01b209040e941dd839603ac2198dbf11c6427c0ee965d2dd200a48058fab061609b432591a703be15440bd92632bd61eb43e989c922e2095cad141df83960c1c47184332e76247a0eec1cb06ea003c2599263097a49441e7849d11c6427c6df895724d23c94b718fab02e2123c73b924d01be023c1c497170832577c47341cb8396516c88480fd2e06427c0ee8d77086e3eacb7392510052008c02581df241e060c17a924522e20c5c4ea969f105249bc1e88ca483bb5c0c10a909e8397072c88481e10402494421b821f24c6062488481cb01fa59e4b7481dc843f08049289703213e44240c08219886e3c72100d10900960804b81909f1aee3eac01a8219241e06040c196e71e3a4914014802313aa003c32c83d128465a7c93742198402077eb81909f03be442210acf1d03024422100c1cb2dd2498c1e791090096072c07e81dd03c32cd484f81df83060c1c92241dd9f560774931415fa41e08140af41dda21200d409e93f5241e442409e884d0341057e0af917081271e8440d80928397072c7d584b324c612f492883cf221204f424e81dd09b64ffc424801107590776259945a839712cc93184bd24a212fc24e910901fa36fc0ee81cb03be39dc4ab848f249a49a41c484191b89077e25f910901fa07740e5830702de49140c1909e83bb36fc01c8033249a39dc3fa816f213e060c18992448397483c2599263097a49441e7804b221204f424e81cb28b64cf20e5c1ff040a469c99b917083130f6492d415fa41e07fc10691a7316e49ba0a2c04b2cf210dc928412b81c2496a07ec0e524b5034e024837506d6003c478850d2489024e1c483cb0731022e12388c880ff4fa44424063842e057a02dc1451b5206246ce806301a6016cc70406380fe022c04e8da500b6348c072806319ca011c0b780e91992061c0688d9b1b620a8c14b84371aba35c46d081fd079a23b2045c05b1a46) (ReplayFast.packedGroup 6 0x4f7c2b1822906964bb4aaa944d04a2193c20798ae823f2e54c798adf04522014026811f02ae5382029cc4f27021dd436098f300a62a341ad8773149253b4469888704861d841dd962b0b323ec4026841d82ce059416c43bbb1e610ec029c24325fa0eec62793810ee629243ba86c129b620fc307862f00a60ad414681ac80a7113431798cd00a6225c36585e325aa1e8c58343bba9b6313c9c08773149218bc3ba86c1051a09045a682712c56226c4098d4c84e3166431d856a84870eec229824306b610ba121c453189e4e043ba86c10ee629241dd87612b2663cc96986bf29b6181c22a862f089a0fc428c8707105e221c20e98cd04e2115c121873916fd115e1a5805b315d09c6443862f148a09c439c445586b62d32138c62f0bae196c13898cb044a0d547d893af14f1114e62793810eea1b043b0845287774e043b08c4f0eea1b041dd8453985a63cca6d8bd90a320fc45ca8adf0452047c17182bc87770eecc799381189e1dcc52494ed0876313ca6d8bc3135226b44c5443b989e536c54e43bb989e4e043b98a490c5e1dd4360860d089a10ec2dc83bb07e252b428c830110ba20c401c83d7294e1c1c20e85010a8a55fc44380a90d0e037409e98cd19520acc1058225048655bc98089068877313c9c08773149210bcc798ab5308e53b2219d0a921421954844442f989e2da21fdd3dd2cd60e1a1fbc34f000d0f8e3b681ab16450f6e275839a87a71af437986d50dde1c4a1e6c61b25b90e9622b8674873f0e7c1d243cb800e4e044ae8a10878f3cbc36043bd87aa169a1ddc3f10a321134bfd8706809b0134af643b591862344a634223844658b21d7c2e7307d0eb615391cd05510eae1bc8006873b4f8c8ae82f724110e6e3bd855a8733199c7e64389affa44021c0d8d92646167c5ed437f967a2c5c5808b0b28de2cfa1bdc14d02960fa416d82dd14962444194837b029a052c1f482db05ba292c167876b0cd210fc428853886f705340a583e905b60b74525877d12210ca627484e5029501b60369110835f06bc194436fa47e40d40c88f1686531ddc2b0430f9e4240fa169c2d30cdd0c2607380df1d210c0e3bf800680df01bc71942ed8c32108a168c8c705871b1c268852c857b4ea49df952a852f08a41a781612622140c1a3885d0cfe231c4ee429582c255dc145d311117a4e1c281427f997e233c97a85b910ba20d212bc5392599087e9d6961529450866c8a885b10be4eec50f4215add2559c0b942058d8618bc6af935484030d3400340618ef20cdc36a8061070e1324a2f41f788fe0e4a0f0c71f1115077e1b4845483bb02fc2e740fd887603f20e5c6b1269d06de3b48afc83171784283418987ee587a0afc4710989053e3058aca828b0dfc020838082870984564413390260bb2095c71f19cd042614d8592810b021479d40fd81da265207dc299043903ce27b84f900e5018619b87790daa0f1a020c37b2a620dd4020836f053632c407981a300e60384030836f06ea0dec0208cb1034603ec0798073063e3ca4b6d83bb0dbe5fd41918459091240b207dc37b06de0dd40208109063d02beb63817a80c305ac6e44041826602bc02080f30356050c1bd806101fa0dd41b782b327f603ec543835b05960b3c4138145005203fc08597270256049c0a785390b32283c97392d11a7a15c41af414f82164fec09395cb0a720d7c97386c91a7a014c2268f9714fd05160a1965d01e60acca228145141e4b442e34145ab960d7c8c093a50c7644ba07dd28f01f635dc2e540fb81f6485a099c143037a0b5c16380af00820dec03080fd06ea0dbc1598133028a04e40a181bd06f601841ba836f242e0bcc7d996e909ca172a0a2c145029e42ac90b834d05e60bc40b08fb322f230bc07f93370aa64cd41738320828b2e5c28f851b16a24bac5b64133a51604cc395814f035a2e5c318801b118a221cc668b510c4e02fc1d19808815f06ac1bd806101fa02bc10e413382724a2a07dc2f31f6502be0d580fd00820b1c16b815f028606f41638241035603cc1bd837506de04cc0b896e9093a0f2409c84e5288a485c8558e7d250a1b04047813f09b603ec425848927d23a140574133858e0dd41b7837b02f6096409c81328083050c1ba836f028a0b1c16880410379057e5908c4d188e01ec5bc4041828652ac0af8143295633ac02092fd25c50106079816d02d607dc1de84e5266e124c02084890b1d057e0b580d306421aa46e4414f86ae0d3459f4145828605aca55837b00c203f41ba836f27f6053c06983210d520b9cb9381451b9209da0a7c37b00c203f40d5816b27f6238c083837506de0754b3a81452ee207d414a93fb01b60d6c1af8583074e0ca20a2ca8701b504e61ad835d035904ce7d9921705ea45e2095cfcd24660bd48c9411f972a0d2c56f410985263ca207ec37b270103ee90b92850dca4a42070c6950d421aa434e847112ea0c8a06dce711345034e3478a24812717642544069817e157a033c3e90436299a031c3e91c7d001e003806101fa4422030c03524c6034c81d806124da1284928821901b6001a030c00700c205b40a24061800e018401a926300d23eac84f8f252dc5001e01a8f25012600d493180d3207601a47d580f9008e001cb7f925a800f034c81d80691f5603e409681150f6e214c01a926309424944936849d1b7e))) (q (ReplayFast.packedGroup 6 0x1b3e0268c748d7f01345dd46b9809a2c7a350c04d167d1a760268bf88d1f01346034689809a2e5a33fc04d18d919be0268bfe8cd3013462c4665809a2cda32cc04d17b5193e0268c728c8701345704629809a2e3a30dc04d185d18160268c268c07013463245f5809a2f4a2f8c04d15fd17a60268bae8bc301345a745d9809a2f322e7c04d153d17160268a7a8b6f013455b45b3809a2aa22d8c04d158116ae0268a8e8b53013456945a7809a2b622cfc04d0c51164e0268c1a8b1f01345e2458b809a2fc22c4c04d170116160268a2a826740c491d81911e2504a687d854324750256b6381ef239a02541df812881f701342c284210386162c1c1814502f25b1c2c4813301f5162e0bc8cf50842070cb6380e90b12566c0bb81412dd2162c1658e8707725bc22c5c04d06fa0cdc3328eff0efd162611a82c7075a0c2c1be4585a482426c0c19104815b372c056457185ce5f921cec39d1ef515ae27a84f1037915a63b68b228acf146c35786c709a21cf4c37455fa59a171495e4553844a2232289c1c90d7221da286d45f287201c2283c6470c090e3e1c7802e89d305ac72c4487828e121a169c63900e616f416944e190fe0ba41738552898b13146d1439b83560e6a26fc35f29aa2d72205c2270fc2102c12744db83924f7c3f0955511ea1664ae581ac89931b242bf94372725131e220887e898b072430a86b904520d2c171880510064f7c3f087f325da5134c0182ef05fa0f5c10491c4807717d42db803b010512fe2cc859d0ad512ce0e488130fe64da2254c5ab0b52446a026d8a7009912363598d8a89130f9c67444878daa2672241d21d083239a2240ce611cca486a1c4c38921d911fe2cc85a1018911f61a0835e818b15ac0624479955e33720d7c4f3035d1186c42959a88b70d6c22cc16113c5115e1b0951288ab1b1c23297cb3229114e36381dc884f06ac2ad41dd8d660b8c4be410d8d520b9c086842682f702fc0bc817b008204640ee40c18182450a217c277205d0d1e39987350cfa19fc2eb87ff068d103e079890486873a7487942ed85c65512164d20b0eaa481213dc27b03590afe9c38465322a17843cd42bd8c62558a10cc3f104310a3e11482ec81235b1c14782c9012104ce1bb855c823f05340de40918f1e566a029c1530e161972005c00b2b650136a6d80530d660af4c79984b0266024402684ff0d861d0c6278721057e14641f88251085e2df45458613039238a40d692d306c217a4134918d023e131c0ab8f4d06bd0afe2178b4a857b63ccc2581330122013402986bf29b60af41a58a45209a2a6c1ad897104fd0af6026931b01210136c2581330122014cc79804d29b61acc15e8b6715062d0c2078b62857b0afc96f8a95057a19da026d8f300a602443a186b308a60b8c22a94db009a055c47b845714ee19dc54d835b2ae2234c46793df25ea0d241a185df08b26284178941a88b31664ae5980488af014c96f809088ab63cc171805301221b0c3a186bf08e601340ab939311a6234446793df10ea4bd4c5694e50ced114e02986b331e602440998743085e2df4026816702ca10ec6e0887127be4b5445a9547274a4eb40d68d3f06bd10ee2cc859d05b20d7a217c05301221b0c627862f2726234c9ef8887085e19dca6d8b47319a58ac15a8271035910be04880530b4a2b3cb1594db14fd0afe96f8ab2826704cc15f984b16e50afe09980910d7e014c36198f325a61cec2f49573157a0b8c1a595a916360d84134835b22c504ce04892d30be263cca6d86bf00a610ec09982bf148904ce361871b08a6204c43a842f0265114e4688c4a8877613c5b78a85159e1694438881325aa226cb3e858119ba4e941aa82b3035a57cc1af442f88c662b2207c5a5039218bc2268de0857b0d6cc4a426586c20512128c6870d12099208fc4df0a71024621d9943023e014cc7998a708a6024461c825115850246029811f328610ecc7998a708a6024433b86b305c60d2c11482bd085e2fcc54c816702ca055c1a3880310ea4eb42cc85a105b2315215ec2e325fa0af460e4091823e10ec029994331e61afc627840f08aa1694358844d0c9a4bf455c83f10a3221e41ca94b1099a13a4272809115aa37e4b1981ca88ab650cc79840f0876014c2d28563023e1134c53938108a61afc3268c4f15561b1c26888fb11fe04ac4a58ab9116e118c1ca8a9917961e3424c8f7f313a05bc8618d52881f10ec029811f328663ccc53845304a308a42d282e306962b3c207858910f6055c08987e302f602a4128445395222e0c5bc86b30b4a0724567844d1bc24f7c318862d116a06b41af88ff27062d7a21dd84b0d7e650c08f8053172263cc49986b305c62b6c53a8c4718b6144c114834b08a630a454c843b02ae044c4a1445395b60d2c11482e3057b0fc428c82bc88771afc2398a990932055c1ca83472f8215e2217cc1d11f62fca08fd94329b62f1c08f994329b62d4208fd4db3286047cc258bd4823f63cc08f994315422ec4029824382c2103a08fc11f0ec21d5a08fd84b023e63cc029972103561dd45508d6517a9047e08f94db0485103e1718acf04520d2cc244243a5fa0b7a08fd84b31e6014ca6d8aa117aa2ef4567961511fd014e62793810ec2014c08f94db17b1047e9c08761189e014c1218c5f31e62b7c5ca877314921dd408f83bb8fc2) (q (ReplayFast.packedGroup 6 0xf7c0ab83f70ed62924305850f06ca1014583450f8ee60fdc3b58a490c160f7c0ab8a6f16b50d963b983f70ed6292430583650eda1b041ef815716b62a9ca8282c709760b7c3da84230152147c2268f03118912165ad834d0ee50f7e5ad877311ae2f841ef95310ed62924207c60b069a582445e9387261a140a1fbcb5b04021dca1efc8d717c22d6c3b986c10eda0fdc0b08aa7217605ec28e82de81eb4dac3c580f487270b8c5b342238552088c1c982de84470f7c2428b510bc2088c5a58061169a103c1af86330be62d1a207c40f0b3212145a883df0bc2088c5a58061169a1abc36186df2b9606b431b954f06ba599446985d70c0e1f9c9a3440f87be17841118b4b00c22d3435782a9168e50cc2e188c287bf12145a885e104462d2c0308b4d0d5e1b0c1ef82df081e143c1af8b4706a229fcc1781ad0c6e553c650941a8a1f12145a885e10d5e0aa4419850e8b8721d49d6850fa5f62d12207c22316960aa42cc83ff081e0d7c67e86df2b965c24bfa81f32dda0ea4b9d440f84462d2c0308b4d0b3a2d1a1efc2a9072714c4a4182a9890a2d441548b4d0bc20f7c35786c304462d2c1c98a7f0c324bccbac9665118606b4319887506c20b3c282835e87272d0c2f083df04462d2c003877d168a146c1c943df87be2d0c1118b4b0bc2146c5a283510efa621c53f43df8bc20d4453f8393872612145a8822316960d54bae8138872717841548b4d090a2d44aae8611168d0aa611180611695088e2e186bd090a2d442f086b70baa2d1419b83df06a229fc15494ed11a6233c9ef88830f1661bc28d8b430e4a11cc43f83ff25fa138417383a90002121c27b84f9037a103c1888223070e1c1466c835f0a1e122c1c988a3168d143e2e186bd09320e5480b8b46844711cc35e837300e2137ca0182230931103e27c84f708e60cdc18f850f266e137a154c33706aa04e43258235058e0aa41be84bb03d2069c0708171081d0f7e2428b510bc21adc317860b0e622524b3289fd118a0b7c36483550272221c1ef45d5926e170e2428b510bc22d346448b468a23146c4cf448582062d2c24283e3168912162f08077169a609416f88d71686040c2b38b4a888f5744020935c87bf07c41af429d8efa1db45c88629053a4bec5b3429d8ef61df428e829114921abc4378c4316b222f4a6a946083a7074c3bd877d0eda2e543448b91103e2d4497d8b6d28da1db434492fb16da14744bf853b088e2d7a0e9c77b0efa1db40a781d3172a2a443448b9110ae2e0a0e9c14f0ef61df40d581d3151618a497988c5117a4f7c96a84fb1b822df45ac85992d7a4ecc31b80c483a71dec0e98769029e2a3497988bd25aa06acc3184fb16b5074e0a781d30b56619446993df03f32b3c2c441d3829e074c644829c83a7182c3178700829f06ac05f97ab023604642e18068824f0dcc00340238056008c09388fc82875cdc3bf407986aa1a62038c1a7035607e40b5807900e21d9c3ad84850bf501c603c81f90286051427b8070828705c4245842500f21c143bc837902e205ac02081f9091612142fd85111d02050c1c081491c5e0d6c5a28b430a3617820a4cbb71756146c2fa4143a4564b2c95b926521723a648fd86550e2d01e60b8816b0082122c0a484fd1efe197483a848500f247f4af68e81029e1dfc1ef81d30dfa050c53f834d0b9d053e32e83a524322edc5d591e30be901e6266803d296e54c43b58a4900f219bc16f8be729f622f4b6e938716b24fac5ef40798ed60de4c718a490d66053c3e887b90eca17d4302892f09020bac03c414f8baa053c5e4946d183d17565db946d1819053e0a78a49107e2f045d596bd0ba920fe52486c729f6147c45e8b1d270e5af4a3e8c16852f2acc55e851b0b4d07e61b181f883f7146c14b41f982d605c4b74836b06e60104245814923fa57b40fc84fd26ba07ec18141f9add2122c37184f700e607e441f81fb83f6003a41fce732136499490591d5249240dc06f84192e7a04c492587a083f714e40509233217e41a494e92cd1d3e082409880df0492106449e93270f420f243fc81fb09f90e961d28f509077098474288f1153520d613084cd007a3a144788a9d0b9e2a8435787628c0317b43008262905b1af49ca482b8efa1582413c48b0005132e02289e889570fa40a9807288673c7c7598655086612ac76d818d099512ae0c8818f1fc910ce7598f1f0caa12ac2194515a13a063c78d44df80821452026c04d09bd0c0e026830286ff01341bf46fb809a1bea30fc04d0c3d208e0268b2890430134530481f809a35d2368c04d0da120760268826903701349f24819809a290217dc04d05f50876026821c902f01347cb4811809a4a4a1c0c04d07012006026896c8fff013475647ed809a34ea3f1c04d27f51f6e0268d608fab0134c2247d1809a5e923dcc04d28951ede026944e8f67013452c47ad809a29723bfc04d0efd1e9e0268c368f470134534479d809a27da3cbc04d13e51e4e0268c608f230134532478f809a2c523c1c04d16111e060268c5c8eef013456e4775809a2f5a3b9c04d18051da60268b928ecb01346224761809a30423acc04d16b91d5e026897a8e7f01344bb473d809a30aa39dc04d16d51ce60268be28e6b01346104733809a30fa394c04d18991c860268b768e2301345f546f3809a31a2377c04d1675) (ReplayFast.packedGroup 6 0x21c35e8035015a06e40a286f10e0a01e40c9919d19a5064e3528475032501e603c8dc2837302b424386a32b4102be03881b92ce602ba0dcc12d034e054403981ab2ba206e403880870d7a07ac1c882ad2de200ac23b8e37093106e60d38151025a01cc01a8041004a06e406881e304765e320dcc1ab034e04b4ae8815100e6021c03886bd0372079c1c8843e837304b401a81ab2ba202b40168087028a1bc43828193a10e10fa06dc6bd1eb1021e0d58151025a574435e81a700e6021c01a8071008202b473791fd02ce05940a286f10e0a1aec0dc838b03560544096808723fa00d4ae88e6f02ce01c40b280ad0082069c03981450e0a1bc435d81b903261af40b6917d090e149411182e102ae01049a687ef11b6082c06d82810d6e3d8c09c8aa08503206c32c420b8fc60d340ecc8f70be1064e0d58151025a00d4ae880ad010e47f403886bd02da45f424381a700e6064c3f7839c832706ac09695d1015a00d40a2870502a201040d380f300e6021c038934d0fde036c3958f711246195420b82811c9106269158fc705e64992096c087006a06ac05684f7025a1dfc0a2412d87c20fa404381ab008217dc096973b0a722d92096c3e5006a01c4056812c810f06ac0c484f7010e1dac2234189806a06ac05695d10ece0512043c03500e202b41f28087025b33ac7154087806a02b407080ad006a01c41f294b7010e333c09686491db2403a096c1ab007a52dc27b80ad006a01c41f28145093230943568ccf07c2021c3918041099a066c3af829b01a6047476c93371e5a030c14f89190c0e04b461d8603183e146c1ce412d94921b1409686e7115e22b43c587c1106e064c0c48b672c1218120c4c16127322d62096ca490da20f1c2ce839d0a36305a01ac363025a0dcc0d58035031201c48fe82f31f9906260968373035602b48fe9232825b01c40d580ad19d60c2409695d107ca334c6678324825b1b8c1848ceb02a205b41b981a700e2010405680350312076473684ef025a3d6c1799028825b003c01a820b006620a402382ab1f3a467c09688631e1e525413695371ed248d440392268557092406f82ab05e63e0c4318eab066252543fd826d2d31082e70d82f31cd107660c480ad19d61b542b89927064d06260d58373006a0104056830900e2069c675815102da0d5413088f1043a0e64105836306c21b5403085390fc60c9468881670a161b2c193869708824d4c2cc85bf09320e440c4867711a60e549ef888703b2187cb1585ce83b354440ec43998b660d34540430986c20c221b5c759069616ca184c1a702a2018c1b983190a1a01c40d583732ce633ac0b683550082574422383e526b24cdc00788f110760c2476b865510690c9e1b981a70a19082e1cc80348223470c7c682f323a903ce3bc83a4815b06ac1b5815109560de402086750c3201c400780ad064e03cc15795d11efe292c1e4811124fa4a442fc8fb324e6039c105899b208e0c2c2ca96cf235504460a880351efe0abc52595d107ca01c40208675099a1cac088833b08e6137c6678cd32dba4cdc24d433b8a724862079c33b01e50c9e1b583792a5102b61bc954302a201041bc800f0c3201c4255836b099a00d419b82af2ba23dfc52583c907ca02b4088928f24fa4a447d9891f01ce082c1ff8e531336411a088c21d0fc6003c33a819b0d320d6c77290792432178c48f8f8707fe394c32a844d1daa26f495740ad808212ec11a816d016a0eb499b830b03de0c9c05681110a5d1a6640e87e281e7069c079468582721f8a30cc1a709ca0c32255c221034e12aa2fdc98f0832104c710447b87ee080436743f78d9e1df45248b9507ee01ec59e43f7972a1b3c1a682e30d6e0fdc56f8f6325f617ea1fbcb950d9e1df452487b5118a221c9ef834d0d6e5414c178bd918be292463585c708f60fda2fdc161185917ce1a78f6288d311a4c01822680030004b6e45e182d6000a2eacbfb11a5170e0d181a700e515f6c5888d30d0915460a598848a1f5f442a7855122651216afa97732be607d4174823d14b506fe76181bf1d99102ea19867687530ea497344059e7e150c79c43df93263d9a1ebc4050ffd0a4e50c892706b2257a108c0ed0526084420096da85070b44abb42758d621674419424fa86652440e5424d9ad651ca113c1c910261fccaaa92ed05de0bf410683d72235071e13a88b880ff0a0c1ef860f00fe1b3cc148b9480ff18c403f828d0ed101fe1ae83510e36089c31882b50c1e4bcc35b9753118a5d3c12687e10fce221c34086c9038e093c75a8cdd0cb6102c03f43df835a0a0c59e83df0ddd0a0e1b1875d0d821b6c14186ef06a2343c45e9387261a06b4281981f16250a0e141840586960d443b4428386c61d742028485038e0724360828319ba226497a878b25e6617c3b442838af6089c31882b50c1e1664be281d50f02343c46287e10fce221c12782830cb6633403fc7bb00fe47d2242c4050afa23d42cc87dd0fc25f143f288c503aa224497983570ed1101620287692ea62dfa202c64d00f60d5cb148805110e1b4466e43df8c5e00621b2c4850ee62fbca198b5b06ca274417c4365954e0d94602848516b61dcc1ef8a490c161ed401888bd160e4b54c1793a517ed0fde80b804f0826499a1efcb5b06ca30143b9848517de18440188b0706c25d721b2cb5b0ee6))))) (q (q (q (ReplayFast.packedGroup 6 0xdc4b3c803300da04ec045837100b2068429f8fc880b31f243e587f92dae0cc4ace8fb90dc63f3cb1782d72da500ce006818100da04ec1b89679006642fc0b78e9f259a2e7495e40338016022c10b804127ba073c12c80251e96237a00bc7251a7235b409d80d7030207fc6898e0d020e05a4b8180971bfa325c179803319b65ba425e8e071bc614fc51b400d86e2022c65d806d00160c5c77c8007002e1bdc006401780823bcc8f581ff02760bcc7558141002e384c0198f3f1de659e479c805907b24fd200bc0411de647acb3c821701e201cc037856107920f2c9fa4011885a00a4b93400d85e63aaa005c08b042e01b41b8800700823d040498241058e0b5412c825b04a6025402386610022061400b80fd001620247fc85291bee00cc106800d036a340c188831905e633c4080808d1e620f4499f86e5111e3cfa046c58d014a0e3a006c20d0066011c7a0928705e633c40068f31011a3cfc1ee9458811b0534525400d80662b14b7287a10019005e65d8cad2535002e04a8011030a0dc4020809305aa0b1c330808b04b60964120806d1e82001c07e88090a524cdc94382f319e202a406d8f3f1e6207fc0198047079e128400b8795001500461b8804101260b541638661012a022c12d8259048201b47a080071a7238e407e803310123bcc04680ab0f4220543de82f31ede02848a280a922720374091801101b644a41e789e7076207fc2bd8d0321ad037669c949d01b710d457b40a987d2047a050c047229e44ca04ac3710082400c045809304b2389406e803319f6096c16a82c7048201b47a080070cc203f4b3c8ec7011a02ac3d093e90ff21f1c0d08095036a404c0ff80a0812b0dc4003806d0082022c049825b19f60b54163866101fa3fe406d80a9012a00bc1fe88ca81b704041798f5a812b01041b8806d1e82400c045809304b2389406e824104b633ec16a82c70cc203f4763808d01564fa43e381a10f421fe4b3c8033012a001a054c04106e201b47a090030116024c12c8e2501ba090412d8cfb05aa0b1c33080fd1d8e023405593e90f8e06843d087f91ff259e40198007004a12d404ac09501431e541e481bd06620bcc26a8f5b029a417a04ac20d03fe41ac2c3901281274f74045c06d06e2001c020808b05e24342045c06d01160dc4178800681170dc40498371000e0104045806d062e0c4c18d9149012a3bdc032ccad00ca05e204acd57027606048c990812e06462c1798f8102de392c8c887f5077a460a045c0d70116019477b4093a01a06140bf8ef7195a4202045d0d101ba392a036c36906e201b4734804121f2024c91980651e1e0604849970306e20da4914804121f2022c049806d1cd2001c6568097020e3c3c06b922f0a7e06843e3883d02d205bc27f8f9d0a42101c17b917322c101b61b48371008202a4036809324660254020837106d2397204ad0f92e0605cc6cc86f71c9901b61b48371008201b4049d02921f2646c0bf8cad212501b61b88369000e010487c80dd011606843e393e900da0904054817d043a0da41b88313008202a40bc8d9901fe05040548cad1e1e157491787bb0dea123c241408b9b3204f48aa8f050dee48a2036d6bf0156424c0468cad1e1d01662028ef280af166c3d340558c9a1dfa025c13b027e44d2011c0fb2d8e5edca419934800b0124a4180db000a420c011804b06c246a2025c04900961d5c4ac818321a606ac4af851b2375012e024833f2345008e0258049000a46bc21c80db2106520c01191a900aa0d5c0b0892080ab06b41ae85c91305008e024800501b65b1c0bc8373237d0016050831701b6520c050830b063a1fac002933700aa07d4011805680ab0284b74805913fe01544c14059808e0124025805906be25444ac863308ca084a02cc35b2771015e05080052dd20c2c99b80db27723a6c0c190cc80ab058474d402381d6402cb2e4005880208440498439000a3b3c681400581b601b4050830b212208448458093096e42d418e8023024a025471390af0772015402b907f048e00140758e3f217a1b9432a82c4800b036c108806d21160284185831d0046049404a8e2720fe091c85380930fd6001402c80f304da58f2036c0a1012612dc21c830b063a008c0928095042210043f5806d077e033c681978901be04b419f805500ae482c37e925f23aa4184045926a825b015402b91df24264a0473d9175251a38bc123808b8dca0b12036c0a1012612dc185831d0046049404a82110fd6015cadc81b5075e03cc8ef806d222245d40458e7a81e7028425b855912f20a4a049c0db009642b493880932b7203ca049c04b01420c2c18e921f24e2084420087eb025a1a5417284ad019e4a94bc49341255a1b94049412d80960284185921f1bba100418e83150982223c7dd82f5230a340c3258ece81e7060c89240df8092012c1af85831305036ea419937014102c6331872e815f1e4c0e48642810f53b4ab88a4880f3428cb81839e80e32db428d868880c7395439e85190ee900d606f80b0803b02bc0d58071025a57440a881a700e6021c02080f30d7a02b403c8063041e064c01a8487003a36d4300821c806b06ac038812d2ba2036c01a8041015a06e40b686fd0312098414b41b98372188c17a82f322d906e69098f0b031e42420c9d06120de0bcc7e54079815e06ac038812d2ba2) (q (ReplayFast.packedGroup 6 0x314c563412b81c633fa017c02f07821492092c51b197d048635c8b0d160a51bc57d411f9e460954087410d82d6209a07fc68104a103f628d829481e70d6c13f40f189e220aa075c60d0579036e3918506818b043420a40a5880607da04fc3f10c6e4e14467936b0a021a1c34183cc81171a5c158406b8e3e15b2028c09f0116014403580a501d62e4445e8161270e4c34aaf8b393296022c5c88a5500d62f5462d950505f22b6a052c09f00a201ac06280a50a3603c45b940a5814a031604f805100d6031428d80db286630cc04f80f18eda001a06dcd2d013e014445e930d2abe01ac062851d0a3613fc5068b1b0292541461982f9157903160288161013e01ac1a388bd270e4c34b4e83450a060d543ae973717cd027e035834d01162e440358051013e146c6968b72813f027c052c3630eba0e5c5b98a49014a5cdc5ac40a580a201ac16894d916f9027e5c8808b81b6014427f806b0d6e02945b9851b2cce2d6404580c5013e04e4aa3950f10da0aa406fc15702f5031604580db014a2dcc028874300d65414c17822326522fd2045c05100d6036c35b80a516e6599c3a18a8b01165d6407a8d59119e2692052c06b01b61adc49b8a490d86029406f8a8b01161cc4b329759118a18cc06293df0b3236aa052c1ab00d6036c35b8051029e088c052935728da115caa3809f16b103ae035943318b5037e331806a81af146c1a6828280a3014497e80d716ce30a406dc8ef00d5035ec12805180a2036c5ef806b16ce0d3406f836301ae22f498680eb30be2c42075c75d181a01ac35b8a49069a035c4618875275a166426895cb183e093c60b40df80d62d9c1a6839317be036c52486c70d6e30a406ec35b2e65036e0358077185223bc5b340d780d650cc60b40a982ae1382028d2fb00a1029614e822280a301ac0288b7311ae23bc623405191ae01ac052805100d61cac0548b9116725624ba440a980d61adc47786cb035a1d24bac88cf15161e2ca3994e7169501460358051014b30044778b5880a301ac35b836127a2055c0b38095011601445c88fe115b50146035808b0d6e1b2c53888c3117a21d496a805125a21dc41e084c7149102861c3800b0289022e1a6865e80d701ac04583630c9d022e045866506c201aa045c0a10c0a18a40b082e311ed01ae314808b00d60d6c06d40798efe01e4459406b81ae02a4052876501165cdc3bf806a81af035c05280ad0152022c0a1814481af02a4052808b0286035a06dd7370c9d035e05285cb0ec902a61cb864f0c5202943b280a10c0a022c0b0954b26364fac2fa84e70d7a0484a58861f0232046c1d18068814b022c052876d0c9e1dec52486e10c5214ac200860306b64dd446988d1110621d405484630cfa176c33440a9814a1db43278629011614ac1ad84010c064dd446780a10c0a05841719552814b022c295842709c6022a04ac361058e025425d40a1a5fa022a049c2e30e3e1acc22a408d8d66119438e86c7114a04ac42085992986128a045c0930c9e0d8c1cb8a490db60234332808b0cde1b1c0ee8628812718a4046866506ba19bc365874305c611645c6860502ae11cc28b93d0811b19bc1b0808d0c9e1b2c314835b01260284301982f0b4e532cc2a40a186b64dd446792f530aa169c11a82c7012f0eb425d4093811a193c314835b01260d840f481f503de180c9ba88cf25ea12c49e898550b4e0b1c312809582da0bea049c66f011a193c302845b0c5102361b0866f26261d7452488230d8e1acc314871f05c6604c30282bf115a1b9c2cc95cb0da1022ec0f860481131cec3c78821122501d636186cb06c901b603a806d0652024c0444075808201b4194882b001601d416b82cf01160ddc003821d0d0a10a2045c00b028a1df433580410112022c036807506520b5c16782dd02f25b1c21084bd07d64ce4b9d88d88113022c020814b011205040bb408982960b6c16e808d0112022c00582cf008242c40b9408d80da0104596408b80da13740458531011a12f431e89cb2022165a046c06d06521374046809387721732046c06d0082052c08d81df02a9022e03684dd3232057c0a540758ed65042036c00b00da040c3b782d7059e0b74020806f00ea40bc1bd808b0a72059c31e8a33107238c411f81bb2f09022e8e78685054901d6020806d0016040c3b793d10a7203ea037d6fb1cfd01b602081031056000a032c9230a820e7202cd3c32d3a0b7a019cc91069208a42e240179e12408c0c290f28023473cba182f300e90036275852b0ab5002e020806500160c5c0368371000e0104b3c800d002e00cc37b8011020e5c0c216843e8023002c04580592e4e004401496e7087d0166045804104b205ca019c06d00820dc4019800b062e001cb3c800d002e450c020808b00b2396c0bc405980160c4c0368041062e0dc486b81ff06c601640839139027e001c89f800305e604947b786f502de123c4048e39077a448202cc00b00da01040458371042e001c1798f6f2dd2149c4b0403386e2001c03682f3001a060406b806d027601041b8800700160c5cb3c801700b200cc7e290b725925ba40a080ff062612f437a816f254e3a5c962848f140e4a5a02cc04106e2001c036800b062e59e4006801703fe42147c191bf020e5ba40a08313097a1bd40b791b1236e394444e848f225a3732019c00d01ae) (ReplayFast.packedGroup 6 0x2d407e8bb104462f6435782e3046a0bec5504235816a0aa411a8b00855302d41ab97490c222f1a07ec0b5177a088c0308bd9069a03f2123c22311ae091c154810305be103c15f931300f62bea15fc71904ce1adc36382e30f6a0afc45e42a98446091c0b082a9065201ecc6e8afa848f235c1118247055201ecc6e8af8848f235c5d3822305be040c100876704ce1abc36384d10f6a01ec4618af910ea022c5d486e683b305540e540b584460d6c05a874d0445072e036814f048d02d611181d900c21dd405a836125be07742e740b585ba233c97a82230be20d6433680b502ae0da205ac2dd119e4bd405a82230e860b7c0e585f106b219b40ab93d10fb5072e0ec80610eea1b0c35980b50d7e134416e88d110ea1b9c2cc95cb0bb2072c2c742dd83b201843ba86c3276a088a0ecc0b505ba1dd435986c30e86015435f822305c60dec16f939311a221d40ec8385028a0cac54497df0b3255642ec41d9816a0b743ba86bf0e860154359837b05be088c162881703b10dee36184d130c6234446a88750f1a1b9c375832b028a0284005819b001e19542a542e58ef60aae19b80a0816b02d416f822308b60dea05ac0b50be24bec11182e30fb623da05ac22306c20aac29592fb070e1b843ed828d06b64a3c2e79385214e1dec163982f0976234c46892e30eea176405a888310ea0b942d086b32ca50aae97d82ab0eea1b0c036813d04461f6c1718b8d311a0d842f843878c6653542ec437ba5f617a21bac70d06da1c4a1b8d2fd00390b7616e83710bd107662e792f905c61d0c0ab809503b10b7635e837b05ba0dd416f42dd89fe088c171838508e218bc3ed88dd051a23dc46985cf0be2220c163982f012e0b742ec438584460d843ed81d886f7139c16f83710bd20dd622d822286e31d0c317887f09c20b84111815711ee0a342f880950b9d0da697c87da86cf58bc082418d9d1642740c69038837f4264819818d2479045eb7481be80cb019408b412d80da04b218ec14500da0c741c1434f80da04f41c243459cea3ba219fc57330750cd632a800e85af0cd416b433d82360cf210dc21b1e890c9e5b082230e1e2d52164d021211e063416443258d821d8438884530d71015e02b873284cf609401f826707c61b04192851b06ca182c35b88eb28da22f49c3969d02ae05840bd8222864b00fc3058b69064a60a4589432584ce54141f186c1175a11340318b69007a00fc305834d117e066c7204267807e099c1938a8d081e0c92194c51b05430d34150432784ce00fc193807f160626dc360832901160d7a194c51b16fe18ec6b44327aa8601fa133cab5007e2da41a789ef0d6e10f417c8c18807f00fcacc8266862b02fcae1426784ce1b5c18a808b261d099e01f83272a0a1da439e87770de60c9cc6e83650f0211941334327807e0c5406d80bf27ed00fe3ba860d0e7a1da40b083270de6190401f86c11c3a216c42f93bb0bce022c52686ee864f1dd439e876906420c9669686c0864318b42b281610c1a0fc42268e1d10b620bc4438ca9315e63d4c668657045a08cc2d1963c836f06ac0db416982d2057c039431d86ea0a0a18dc6b70a2104566618114861f1d841a68b6085a7148c18742a58de20ab43524137826e0a9209dcf0d0caa3bea025c04b1d1a43d209bc989276d04c6c928ffd0635012e09d8131009604dc6988fff0dee3daa158c14905620b4a18dd65f1fe10c663aa800685430a2c67740f981f2128429e82a0830b384418c81851e56106479a43198bf6415218ac07f0eed0ad632182b50d4109ae3bd81ab001908f69f3826281170d8cb9b8cf50c8e1b6c39192d1171607d421b83c106ee0d9c1358321011608f40e643138c4e02fc76f43098d7a1cb2181c599047d0bee55d85f284ef0d8428241e584ee5e1c0f280cd00e508d611a825a85ef126c22080a31c290bd604a84e0800311cc00042dd8daa075445890cb0b320c2c34884a6812f08d404b42dba09659d414b409180da053c09e81fe80a3024402840798c9a01e204ac64d012903c60788050810f1934043406d80da014216bc55100a10b563cf805085a70b4c02842cf8c9a12220d7c1af00a10b163268302857b62cc028406180c20142158c73700a10ab632686fa8557130c02842a9b0ee014214fd69b00a106de0db8050853b16d40284297a71a014214acad700a10a4e77a8050810b193404242839d520142140c9ed00a10426326810884ff59b40284279a04e0142130d3c500a1096e4fc805084b35324028425591d20142129c64d05f509469ae8050848f5de4028423fa642014210bc27900a1084e67e80508423503c028420f8c9a318a106cb7100a1082e5c4805083ff64240284103820601420fbd80f00a107ae326975e83cf1ff402841e3aef601420eed75d00a1073eadd805083771934b6941b9abce01420dac64d2969064e8a380508313227c0284183a86201420bfd46500a105cea03805082d316f4028415f8b7601420aac77900a1054631f8050829f18f4028414b8c7201420a4c62100a1050e32685d0828319342e3413d8efa014209ac64d0b3d04be3398050825b19c402841058cea0142048c09108c1038e29d8561201213d4271800f01c604147728135025a04d40954105801e402424596e91daa04bc828816f000e3a847428035020a3262096ced52ace))) (q (ReplayFast.packedGroup 6 0xc3201cc3612d8d001600e80051d0601e40884005803a0df40258053007a001483790f50e8e4094382807900aa3e6429d812a800b00748eb800500a600f4104809500aa14ec033850f22760264245911d0072104c7694099a20a0bcc7b5409580a60074382906101360bcc03c8fca80cf08240028053003a32643e287d3012a0534245807902f2026c7b996c701d2280413682a300ce46b475b917e812b32643e387af012a40dc37f8fa6812b0bcc04a407982de122c03c4095841200147e08fcb14021c147da81bb02fa3df4b63824504da026203cc4250559014e029801d012a01e4b7d83070df101e6052809502a6014c00e80c10016157403c40a5866e025203cc017007a197419d4053803a01bc00b803d0a72007427984f509e2025403c80a5209e014c00591ed0442038a052c4f309e201e427a842f03d6038a03cc1eb03bd014e0ba848b0541005e03c92fb003a005c38280530141005e03c80170ea200745168361002d025600e80a0802f00f497d93d102ce059439280790d7a121c23986e3003a0254a0182a5098e0b9c06282d90402002c1889165002e122c0b780a5088610dc67085ff1d6202a44d584811e86061200bcabf093205f41c583a12d8e3204054801708ba0cc43fb87f90f5e1f2405c8bfd1d4e11340d040b985e6471437f80b8812b0cdc03cd2fb003a00f4157805527a25bec04a949500f2002c007813b220e37da09dd2fb1efe0fa40a14095807a4bec9e8816702ca015400e80a1007a01547bf82af003a054c27e8a4b012a0f9439383fb2ee1005e00b813b1fd90ab674080a88543109415042ab85c600ca154d2fb16d1077e6fb90b303be0cd2150ce8501510a2eacc80a884af164c98d8588848f11fc39040c98192065a11ad3b30eb1088e1c681190ea5087e6b798cb0a7a593a10cc1610a360a2c1a341e7904a59020e3c22d06ae071a0dbc6cf0f261ac42b1868f0d8e1a2405481b70c360b8ca4b41b7836e02ec3448a9902ce05940ab87930d9e133434781bd0b32167416c867e837b0b8c1ff87250d621b1c9d6848d115e190c97a825b03ce08943508357069106de29d868f015206dc0de86cf1532178424995d70d660e543c984310c261f5410f41bd836e14ec00041b78d1202ec054868f0c3651f442c84650a760e0438f8539036e1b3c26886c71bea0bb20dbc53b02aa095a05dc03f0d1203f405d81b70d1e06f411182190151088e347853b09a2000436742198a7611340008055256906f6054861b28fa216c42f93bb05c60c84a9d867f0d421e4cc1783bb0c8506de05d80a901fa14ec01f868925fa186c0db8055064219fc1e293730dba273c1858317028906de054803f0d1203f405d92fd0a760e0436986e30c360fc424e844d0f221e8c30693eb0642216c9c3867f105e221c4339559078a4dcc20d85450a9216641ca83d5033a067c70f96d92ade1af448b89cf023604641048203266e23cc1858d40817702a407e844d0a7600fc34484cd0176066c0db861b07021534434936b27d506de1b880bb836e139c07e853b007e06dc16282190fc6054c370853b00aa02a42268df109ca0c340de80bb07060bfc3818e84843303f429d803f00aa02820dbc0a901fa113429d803f036e1b3c02a80a100a64afc2d28792836f00fc07e80a9089a133434781b70e4a14ec34486d505561c2438282ad09f21aec9e882e9133a055c0b382d90cfe08041aa83610d4219b44028887009e1e4a100c6d50d760b9c516831f0ea25a120dbc53b0152186c1c0885481fb00fc39480b525f6186c31886a10c5a19fc2ee868927061a3c0b0991506c203f205ac03f0e5202d4370803f09c611c429584012d9a19fc1d389370d9e1acc2d0856f0d8a220c45a81ab310103c63bd80a0816b00fc3478689015218340788361016903c601f8689015203c497d803f0d1e1a24054861b07e20584c8a80fd807e02a4306885f27761a2407e86430fc6538a07ec1ab10b221d442d88872a2660bc49b83f70cfe1accc1840f18d1e183405ac6a125f6086430d403f91ae0d8c054982507c602d422687b70db600f4a7f80f10bba0fc439d8739072e00fc26882e30d6637cc39a808b01f903c6054982507c602d436d94ff089a1edc01e80f10e761ce41cb803f09a20b8c35980fd01161cd43168df281fb1e3c1ab927481e31b6ca7f83970a3200fc47d875906424ea4171869d10be022c9dd953b0f0502d63db87210e221d8423283f1322a0d8ca98839710b200fc19286b301160b8ca858732815302a405a8659020602d4054865906c61b6c078981f0bd103c605a80a90cb20d8c1cb8775044603c435f80fd05be1344232953100d6114c2ec808b0be10236171808c81fb02a405a98250cb103c605a80a91a5a1962054c0a9035603c42b481b681e3088c07e80b5027a0b8c1a681ab01e208043498235069e0a741aa9749160108d605a81ab01e20804550813d00da0cac082859912b62f1a100c13d03560b5c05040fd8446182c17186b7069a06ac05a92fb1762058449b8bd90d4e01ec2f994b9118a230c5808aa106aa221c43a982f30622f3a054c223048e03f4054834d058902a611180fd016a08045508229046a182c05484228403088c07e823505ea080211ac0b5177a2ec41c081610541080607e80b5044601ec58040fd844603f40aa820081fb) (q (ReplayFast.packedGroup 6 0x184435a871916f2158c03381ad0c6e01ac36086c300de04e4aa787a911a6233c54293df0f16539ca6c80a91532059c0b2825b044a2234206843b0ae901be09c974c80d7004403380170e422de40308059150a04e4035806f29ce02a2037c061002e184435a94ed11a6233c9ef88870f1615d434d841329b101ae00b80610b32166c1af841d09c1019e0338011002e1c8435a8b790d8212fc035821d14e2651c542406b8d820d8400b8c8903b9019e0088721002e018402c82f5150901661a892f3118a4f7c26d857f06bd005e3d3801700c2182c35b805900ce087439888bd261a0eda033c0670f4e01645b794bd1811019e00887a7002e018402c860b16de104417a8b1880b3004461c40178022005c61c4053b0aa553c0d6401796de0b8c3d386c10d861abc1a680dc8003005c000403f82c22e3201ec78b278e102a01cd569269250f2014c51f0a321ce2012c51f244253ea011c68b2a550086036817e8027185c28f8b1c8023040c0108007177214dc0108013007a1db43aa853500225ba40118025177214dc00987550bd50096010803d00262ee429b876d0eaa14d400896e9326e05da008c0111d7210dcc9a80f70202211401280291fe23d3c818903301ca150c08a4029830e3d9487f90fd220203e48814025a05648ec91e92391f3e04a41ec8fac802700840148319005200f41cb853504ce00841d58041000e00fc01c8437004a014c02c993502da05ac971801309761f3c12f87a503a2019c92c92612072493c073853d040d019e32a892280b30b240df86e50319014e01c8025019e00a421b803d072e01040a082cf2bea1c9c08c8492804b00a401c8437007e00841cb8007007a14d413386470756010439196732d8e2bb450d82c9037e0094372818d10160b3c02c4039807e00a40108397000e1d3c29b8535075606ac01c403f805200841cb80070e9e14dc01e853504ce191c1d58041034e068c0d587232ace2674b2e86ad01a6004c99b806b00de01cc2cc882d02820b3c4b289cb00ce391c13186510ca602a401f896b2606093402940739d16145432a806680df0eac0d58b8702823a2c28a8c3104e216942d0880104323052035c0290a6e1c8c0108397000e1d3c0d1899d0756034c99b965d2dd200f402081a7035610dc8058b8703d2050403983eb0746097c054803f0a3e3802033cf13247604cc0c79567212d01662128134805300840938cf48043235c3a1802901765664010403bab3202ea014c02900ee099a014c3e3304a0084014819b008201641a686af16aa2d84a36803a80b3016428f803a80b3182c47588c70f1a1524226803bafaa02a2014c3e30c8e6094010872300760d34323860b00ce146c47588c5117a231c4178887270e1e34161851b0d5e182c1208951129a00a40548059089a09ec00f98f5011e152431880eb015609343d085af166100a632387230051019e3918b53047200a4054403b805202a41a6802b96aa51bc5b04029817e189c46f84b502f10086c12804b00de01dc1eb803b09a2008403580672cba00ac014810b0ace0ea4410406b8106019e025806f00ee0f5c26880212dd2235ca9880670047041cc154021807a008410e876d29350086010807707ad00861b1953100d6008c1bc803b009600f439186db05360c8c07085670d5612541738821018e0082011c06b009600f416980230ace14d4410406b807a020c08782d3013a012c363853b0e461b6c011853510425ebc971993501de23f4ad181010d5a10dc19583771a1601ac45b85ab0a5a01e41254023af6a008a041c04b03560874a98876707ae134436380830b561acc1b983790082066c3a180bb007a1c8c36d80850f6e2084232808b023a5ba44ba939901a6210c41b967510d622b47b8854b0caa4eb2045c32305c23b2c2c4408587f2394c191831f0d5259d4973816d0495020e1b9983305c60d2c02581ab043a1d9c1eb84d10d8e1c7c41084651d9619da035d5310e8602ec041947b00961d9c1eb876d043a13441a5803d104211946fa806b0b52190436b808c8107012c3b383d70eda0874268834b0a6a2084232845300d6171404585a88097012c1b540799042087401d86e30a3664b43f481b5059e200420f40678eda087401e836302ee5ba408f403b807e019c025803b00df0f8c10e406791ae208436c806716f60872033c0a9007e1abc62188bd270e23144438e4327d609f41af403b8076231c3c680a9007e147c226989c80970d441cc403b815253ec01f40398072001401d836f0a7a04ca01dd23d2066064478a40398082069c0d1853904ce191c01c803b00960874778806700a63cb44cc8a0e80cf0214773814080a7048401f8357064d012ea9a83130152048401f804b28de01ec5b0403b808210ca01cc00502d64e2c1914011800a14e43aa876704ce00440988039043a0c3c02980bf0075014e0548121007e51bc025c07b16a900ee51188df0106028c06d80a90a3a00fa01cc0050a721d5401d40118262245401d821c800b00f400b8053000a153c29c4005803a0014029803906da012c55280790021012e00e806e807304dcb7d8420800b007400281472df6085401c80fa800b014c00b801d007a001400580ed03865254c9a87510596040402a817d09e213d48f6400580a6005c00e803d000a1c241b68055038613c404e88df01d2) (ReplayFast.packedGroup 6 0x6ac01e811f06c206b400586b330ca234c44387e70eae1cfc361862f0e3614ec496876306560cb419780a102760ae40a198cb07b212e402f97d5101e02a41a9805b2c4e105c2048e2d11125b1c1398ee082871834145413b8c5e45042e985d70c1a050a08fc6b330ca234c44387e70eae1cfc361862f0a76047c15982c7035a04ec8a0892d0ec6174c2eb860d065a0cbc0a1c3d909960a1209dc2b330ca234443a88d3110e1d5c39f86c30c5e06ac29d85990b5e168409085d70cb60f7c88891150a9e0ddc09bd10d0dca43ba090d2ff03aa11f208fd86511a221d4361862f035614ec1be832b1d92117c1ee85af08fe02b486e83df23b502b62d781ab0a760ae432a85fd221500f61aa82370b1100d6001853b0c1e00d41ad835d048e619446988d1110e1604c65887505760acc001853b006a0d741ad82470d661b0c37384cd08be0cbc19687570e7e206c1aa81ab07b2017c2ac87d930ca234c4688883267a00f45c5835e807b18bc38d97e1093e06cc0ed4035acfa234c9ef862f051a07e2014c28d0e75002639e92df0b6d000e00483f5299e00a40018531002e00d4056803d00e2047c069851b0149047e35980550a3664fc0808083020f0be4018405581de0254121808e807b02b48c0810706b6237498d88cf25ea00f402a873c820f041c5b4851b0ed1041e3178701155e087c12b40ada30220841eb81030a36619446792f500aa2abc10f858880ab0d6c4b896290ced00d601480030a62005c090882107ae040c07998650d6618bc7058aaf0b1216ac4b988d2800700240148005018e539c0018055002e4bac27486ad02420f5c025837b0205002600b80a9089a00a402a8009006a4aea004c055015a005c054844d257600a406383ff1ca6001400b80a9089a015428f80bb0c5e17bc95a905b0012043408a4009872a005c054844d00aa10c47e192a3094200246cf858a815b00a40568057006b14c401a40ad802e02a42268055257500d605480170a3e1464083806330ca234c443962b1c861664aac87348053015400b813b0052015496680ad1d3e101c09b81a3008205ac003800f006a09243d087b1023e559c916411fab32015497e8c9d0802050440092ce805357b40148055259a015400b840102824b3c40087410a3623bc08f80d280530154af692cd002e001496481430152018c26880288287005cacc8121009613441eb413b8152113495e40ad815a015409bc299002d02b602a817102423f343338017015a157a09acb13017e04e4b3e4133b0226162059c0a9086210dc05941318d7a088a008c011036d04ae00881bc82530044107412780220ad2090c0110589047e008979280ab004402a411580224f42057c011015d0446008847a80e30044038410d80220432087c01106fd042e008881e80070044001410780220e02081c0110fc5040600889fe81f700444fd40f980222a4207bc0110f4503be008879281db004459940e980222512072c0111281038e0088b5e81c3004458540dd80222cf206dc0111729034e0088c2c818f004429c40c580222db2060c011130502fe0088b16817300445f240ab8022308a052c0110d9d028e00886a0813b0044347409b80221a2204cc0110cfd02560088642811f004430d408d80222b7a045c01114f9020e0088ab880ef0044555407380222b52035c011121d019e0088b8280b30044595403180223072015c01106c2094a00bc02b015201cc02c806d002e08fc10b95990b320e5410e8f5280570044035803116f201dc36086c3002e01cc30886b500b201b4033851d26ae00acaae83b5274a553c1aa8875029e0d7c24281ac80ef0164030407380621c8202cc07300621c8400b8059150901ce00880310e422de4035959900e5015e008805680d700c40338b6080af001400140318062004402b86b905c6019c3b0872902c223da02bc01106c2019c3b0872926360d6c10e82c7305e077404b873300ae10aa018c03100d501ce14880a8806300c41b0807280630d3400b86110062019c98d8b0c80e70d3400b9433117a4c34c2a834d00ce4c6c556982f03ba302c317889480d70044039834d002e28645f6806b158601dc19b86bd09ce12942cc8f53072a52c203bc011069a005c30882c500ee0774c148b2080ef00441a682e3002e184435a835506c20f0c590406b80d6005a039c011002e18440398a1900ee0ecc56140778022019c6098465069a005c308856300ee1b1c36686c118820184acc982f01522c841f8993b03c222f203bc0170c22282a039c34d05c6005c35a86cb01b9019e008806705c601dc0398061043a11cc36092fd01061ca42d8807530a61ae4045880330a9022e1b080170d62204c43a84b3306e1a5cbb98732810b0724114861505c6231446187e108d2373a041c01100ee019c10e80170c2227040418a1905f22b0a041c0170c2201dc033807300c208744e088bd261a4b5417192fd00ea0d6cb1b40778022019c03b82e30e524bf438886cb00e64f440ab8b8d0d7201e61b081dc80ef01cc03381d90d8223bc03b84cd00220d3400b86113052093c590982f188101de00892fd27a20594239807300061784b2e816d2716575c26f825504b901ce008806700de1b04162834d0022005c2d286b10c121ca454485d530c901be97e800180220002035c6110765019e00880170e42)))) (q (q (ReplayFast.packedGroup 6 0x6ac0018005018e1dec2b04045852202a400183370daa01141af81ad06c207d4968864527060f040e682f7014d01160018825002e06ac078403d8a36049401ac1b1119d008e31788d3046a146c29940198cf603fa001c003006a008c01e80192a0a02a414880450552008c0248034808b008c01a803d0032011431780030d861f3416381ab06c260bcc1a80972f860d7a00cc02300321b0c31780350f9a011401a8003004600f400c986511a221d446988870c1609b40d5847f06c216049be845e8033011401e80230c5e00d4305805500320f5cc9f88c5117a221c96a9863008e0d941aa81f12c8101560118035151a01261ad8967008d011635b8034807b00d435b8035004601741ae8047119e1e2cc9f80450566182c46988870b0218bc32d87e7050e234443a8003001606ac29d8055048200f4361804900fe0f7c2b5911510fa04da02ac03500ba0114159802306ba011c467878b327e0f5cb07862f06ba015202ec023006a017402388cf0f1664fc01a834d035901761ad81ac80ab1ea433b4045804618bc01a860b00060d7402388d311a2233c3f3888710ea1e2cc9f80550d86024c043959901520a4402f869b0cb6166403f804500b9017e01a860b00460d7402388d3110e233c3c5993f00aa01243178093010e566405482910fce000c03f804500bd012631785550b5e24b2022c049008a0a2411692fb12b101fe01180352b3202a41488003069a4bec4aa405f806a008c1ae8047119e1e2cc378093010e5664054844b0812104c469888701d664fc02a86c311aa1f0c46888750c5e182c38c8003035614ec2fe80ad0f1202d432a892d0ec64cf402f82eb05e2032406a8c9f1a2a62dc03f40d588ce2224453822f045662f2064cd33068a09cc44440b580461b0c1ae80350c16000c0d5914121be4374439859921b23a4c245890c815b0d7405a8655015902d6496813f0ec502b6361835d22825ea486f8d1d0b3210c409997f506bd024e011803506ba639c0234087806a008c1ae8047119e1e2cc9f80552e9a19da03fc0d904e6132c68c8c3c80bf030cb6398c3032d017615b82b90a7616b432a85fd0a1e017405681ab06da4c7a02ec1ab0685015603f803d804600d401e8055052202a4acc8ea480ab0d345b44047a9da008e01a860b008e008c06d982901b9008e01a86af008e000c02a8103327e231445e888725aa017405492fb00be51b401180f9035a11e4071402387e21474c9f88bd261a23140b0955f0316008c04585df315d017e02380350c1604d4c1480c480bb000c01a804700aa1abc081993f118a4f7c30581ab00b6585c1ca8e23084a5b1c00284930fd2045a02dc0593052019a02ac28b008e00d43058003080e016c026805500f64beca6a810e80ab1abc97d94d500a9016e1208047006a182c38c80030aca18b42d0805b00ba06b402f88b5115e221c3c597a90cae23ac1378c3c80bf1abc0d597df0656074c050405d8092168431686af00f603941a68d0f12de27d44618451089607f4b478875065e5f7a02dc5a10c5a159402380350c161c6400197e113b2220428e889b0cae102497d8799018a08b405f404d9d1203b2023c035000606ac1b080470d5e0134c179505058e025c054837d03aa0cac185978306be0d3475c815725f6303c055402382c2008c6934055818a51b4071404d8006011c01a81030d6e64fc46293df009a03e45678066809b000c01a80470d6e040cc9f88bd261a388c9c388c3009a08a401e80552a5a02e202ad93f117a4e1c46293df11862b3c0498030809b01dc04992fb0105011e08880da806b000c01a80a5008e14ec07e950501364bec02a4047806a028c31880030a76011cacc80b4808f00d40518095024e183c01a80a501360d5c02388050fce221c4488cdd2f5207542cc83410131011e1ab9628806b00d43b4835b0f661eb4001853b010e233c9b592f505c600f439e81611172116c1f99553046608c41b2846d002a138c42984d929aa14ac4008141258d00f697d8002806b000c97d805b0b4a16b42d7803d006a000c02f835b2cfa23543e18161008e233c9b583f325ea06ac29d86b305c6116ca3a866d009a554c2eb8233046211b4acc80a90b0a0172023c047008a066202ed67d11aa1f0c468887511a6221c361862f0f0e1e1442787bf0f56032402e845101aa048c32d89e50c3a0652064c5fd0191017e02d85a50b25016e001803d06b6016c97d967d119e4bd446993df0c5e5664054860d00be287c35988a9125a047e17898a10b25017e02f805b00065664054803d06b659f446988870c1a160415992fb03561acc496832b06fa0d8422d878e80bf00f41ad967d00b6000cacc80a925f6233c9b588d110ea1b0c0d5805f02c216441f882050a1219f4c41858a80bf13ec39c405b807a00d400181ab0d660b8c02692fb0b6d01361ad967d119e4bd4468887511a6221c317953b1172171411285d706c24ebcc1885a8807b000c01a86b3035616ac01e986511a221d446988870eae1cfc361862f0a76047c0058361035a016c2cc85af0b420134007812106da175c32d83df1dc63fb42a78e92809b16842d685af0b3216ac08f8361035a1accc3288d110ea1d5c39f86c3035614ec15c86550bfa143c02f8353101a1e54026832f13c9013639f87570f2a134c026405f800e0db41c4405b8b56) (q (ReplayFast.packedGroup 6 0xa600096290b1255542cc810480470004036800d06aa0d6c09c876902a204bc14a90e706be16240ea833e8007000c011800d0eee16ac40c82e30022234446792f500522aec0194029800221d4359800d0d8601b400b836104ee4a3c2d485310b6609d433b40238002072a00dc6af088a4b62008c00d274a1d24aa395710de61b2c3f6400d81ee026c38f801b013a0b8c014808f08ca000c05286c70d66004404a8103045203bc0578563198e18543cd87df100621c43f89803001a555417782fd02c612a2008c001004604f4001801b002e566400840238002008c03080a480471acc00d809d0d8e00a4047846501361c7c171802b013215943cd88712a16216401180a907e26452015c0010d66006c04e86c70052023c232809b05c61c7c0a582130056084416a859902be0e9c07785630d1a1e6c42388710946555400b8095034a0a7c15884f50ac100ae359801b013a1b1c014808f01360b8c0fa897d014500a601492fb002e2a640b381650036000c01581f3005e0042014c00100520184015c00101324bec00b8a9902ae006c04e809b014a1344077859d025500a600092fb002e2a640b3816502ae006c04e809b03060b64052859909a204ac07740238002085cacc80ef072a4bb404a401ba5fa023c01184e3002e006c14580010136025411481030046138c00b806d05c64bf4047801b2a5602a4402823f27be648c07740238002018405286b300da4bf4047809b31ae005c0b0801b015208fcacc80ef015e166404a800d0c2a5f042bb401b8002026c0b082e327d6071c42f80a327760d840ee800d8136025408194e28017000403c4005861a0192001c0610003002c0008003011e006c02b40038002002c001803b0129000e000800b0136003400186bd00360b8c1a5802310261fccaaa82ef0b320cac002891a80470d2c11482e33271006e00680010016000c35e801b01360b8cacc84e708e2125404a81032962044c1ca85128037000400580ba801b000400580ee8003002c006860b0002016a006c00d2ea6008a006c003007a002c00680010116016435b80e90036146c05882f90359006e001801b0ef600040058029017e01ec062402980de000a011c001001a002c045807b01f1006e00180552a4a000a000c029002e003400581030046001400d8003112600040634029801a002c08180030ef6001a011c0450036000c03f802b059a0b2c043401b8036003400581030356005c1d580030d7a365c27384710b3212441ca8f530cee019c0fd92fd0061006e006800b020606ac00b83ab0082000c00e8001018e4754905925f003601c4932401b841204fc0d58017001a002c00186e3043202e4041810101f6133c15d933e801b000c0068361058e0cdc04b89370056005c02484bb266e05c41ce400d801a4bf400d8599000624dc00b80490c161adc01181ad0c6209349af80a905660c4a011c00b00f60d3410c80be8037000c049800d801a002c071807b01c1003600d80490019006e35b849d0c16002c001805d002e000439788c5117a221c9c3801b2a0a02a4226947d0062013cc1780aa80371adc305849d00ba005c39788bd25aa4e1c001800100165664054947d025224ec05f400b801a00a40238049006a002c01186b7003623e445e92d511ba2d4a024c51f0515011e02394ed119e1e2c0118035005220846874047806a002c014860b004618bc1ad8b5310421f5a01ac00d0092002e01a800b06aa000c369800d29da234c44392fd0d7a139c1ba85992c5602a4bea800d0046000ca92882106e6390201ac04700d2003405480290a3e04e401a94ec80d3011c97e80030d7a139c23884950922046c08c83a300d200a4011813910421adc4fe4047a5fa000c369864b008e029c35e84e708e21254248811b0746079409880b71fea2302053c029001a02a428f8533110e58ac2cc800301271af42739340808f000c16582c7059a011c043c4ed0d7a11c424a94b1067a365a023c02306ee208400340298126008c02385b70c5e00a2023c28b010e0014006804729da234c443807f000658ac2cc869f0e2a583434883d28127015c043c62f010e4bf40119599005216da043c00300fe003402394ed11a6221c05483092c55011e1ad80230e76011c97e8758808f003424e800300460d6c023873a80ff0cdc0014057801a012600180478a760002011c003004600f649b8016804700f4024862f00ae008c05483f1197a1c1c3ac88872c561664aac88108047008c01e8049008d017e1af93830359008e01e804900061b5419b800500464f7c35e95990e2616acc91858880af14ec01e80490006146405495990b561624264835f03da17042e18057009200f428c80a9008f56642d5858909920d7c023938310e2206c71d404980ba005c07980490a3202a202ec1ab05ca000a024c0030d7a01242cc934100ab139c002404986b653b446792f501e656642dc87c30a7605840018337007a13fc1fa9181060215040ca8197023a030c1558b752bee0d8406384af0211011e00184e70d7a56642c494b1067216aa006c003002e06ac3bd800d00061dec002949a808b09ac001403d808a000c1ae8937007a005a022c0450d92011c024800500aa0c6c00b40558736000a024c047008a1b24001831b002e06ac1ed4047808a1b2427f8047063614ac00b4047818e) (ReplayFast.packedGroup 6 0x7d40d640158b3208fc05440078002000c0aa80150ed20b8c0088365000e006400586ef11ee055c08a845b00410066000800302aa00543b487ad000e1ddc1ad80230f0100560008029000e005c00181550d6e004403a801d002a0524024989f003d00560008007002e000c0aa86b700220d94b33802b002a00645b4402b8002001c008800302aa1adc014807507ae599431b89c114f206b449c82f9164d0056000800700060554008802900ea0f5c01589c1117a4b543a4835500da00545c583ec8057000400380110006055435b802900ea0f5cb32863313820d7c5688a3d05f23142014c001000e005c00181550d6e00441b296670c2e184405486630002000c0aa94e718310076000800302aa1adc0088017000e01d400e80490016007e09c951e803b0004003800302aa1adc008807507ae59944e0862b0c6e22f496a874906aa006413481ac803323bc003c0010006055406d82e3001a042c0088017000e04540ab85f3011a0124005893b01b90056000806d03de08ec14b4011a5fa007c008801511de0024acc80a90032184c2c940198002007c00a88ef00220074361835b0e92234c004800b0f1e053cc2981490d66234443a93df025a166422f82f10aee164a00ac011002a007400f873b00522a0cacc800b015204e47a440118002000c00a801f002e03cc00c87b702aa01b40158149005e00cc1af982f027206b40088637119e566405483f126e6162499b86130aa6098a019c001002a007c00b80f3005e1cfc3ab802b0292007435986c3093a4e9446988d1119e220c43a936b2b32002c0548139035a51e4235814f0066113c224812d0b32117cc49832f065a4c52019c001002e4e94467936b1c3a234c3f3882f0c660904361957f0086067c0ce818109aa00cc11285d731f20962019c0010c660a2475a81d7278100be000802b0292007c00b803303ce4d5c01740338002005c00f802b029260bc09c950f005f0c54054402b800200743598015003e005c07986c300da00ac1da8875005e551c09281e7035a0d540a58484805f233c3c580b08053005400e801f0d860d44bac802925c100ae0008015003e005c079806d0b5600bc0158139035a027c01985888057005400f801701e616ac01793df003a4e0c015402f800200743598003002a007c00b80f30d8605540368034802b000400e801f0d86005c001815500da005428d851901525664359802f0b5616240198035900a22d44698011274a35e4029835506be18ac2424033800202a49ef83032aa900be0008003002e005428c80a9003a007c28d95990d861acc0aa806d02c20d6c96f82e3002219dc01f88d311a2233c2e2888310ea4bd40a88361090a51d42d482253076075414b40098002000c0aa8008802b0074359801f0d86005c24e802f0092566400587970f3a1cec3c7859301520b8c31b95470ac6184c47b949911a615f40ac815d27be0fbc206846f0af2071400a402f8002007c0018155005e0026004873a805f208400e801f11de198c3809841005318cc02f401f802e003400f80c5020200a40248083020e4bca014c001003e0314006834d020224eca8380bf06c200c40ee82f90105007e0008029001a005c28d802f01f2007c0548067092e0e5410b401f801a005c28d802f0206541c46293df118600a407c80c1003a303c0ad8067002e146c01c868b0d5e55544f082270dca113c00f402f800200a4006801d00da052400581ad2b3202a430b8067005e01349b983c5266e08f40c4402f80021abc00b9473118a185c0a4851b00da18d42ce82252c0a6432014c00d002e00961a6821880430004003800302aa008200ec00100060554003801d00431cf44778b68803b00040018155002e001c00e876901e64c6c031959907ad0076000800302aa005c00388ef0a3600741eb800b027206b4a87874b01be02a200ec017003a03d409c88cf2706079a003c0010006055400b800d01a6036c0038218803b005c09280f5119d003e39d93c90eb1001e1a680da8007000400e806d0006005c0a7817f0152147c010819b0346069c0078007005200940738449020a09e42cc81690cee643447085e5006e080c1ca88bd118e4b543c68547099a00bc046806b09ae4f02017c1e7274a17bc55840258a3e00942a48a8d011a21a4433835b0f164b54a3986790e9100a600081e2800f000c1a8800680430004001806d02fe02a430b80170a3e053c00e838306aa00840f1945b07ae55740814021800202840368383003a09440a984fd020a57a41829372803b000403681052a4a139c00e870b0141000e000806100060034010873d0d8600bc09c878f2ae2233c97a873b011219b40ab802902f602a2017c0010042000c006873b041a0022014c0010e7a1acc00686c302721e3cab888d311a24f7c43a814f0e760224489827f0b32047c37440218052005c01080a9005e000400685b910ba4fac28c81ad013e072c2d5402f800200342dc885d1c3a4fac53986830cfa20c4036826d0eae1cfc3b4800f000e004416088d110ea00bc1958264805f0004036800f04da117c375859909ae05cc403860731e900a6000802100da00341aa8139028a0c74199820d04c2003c16d88192b36280a010c0010041008e262962880070004030800100da000c011801111a6233c9ef92f5005100ae1af98370b11))) (q (ReplayFast.packedGroup 5 0x21c498698550eb1002e0008003035e155c1b286b301524bec0d58561099a002c34186c31a4e02e2005c6b30dce2c7445a851d27be2f74aaa8aa28013000c0038557001206ac73f8ff88013000c00081af000e00140a783670aae00240c985ed03fe02a4028800f00163a141f3843125a20a4c0f4836121cd003e001855700fa52cc0d480cb0aba05d410a80b30232122c393400b8002001c0c985ed029e07fc02880a901a2009c0dc8e84801300041418193005a0b9c10d97712eda0704149975501025b6c4e54007800204f400140058006000415e40038002005c001815500220024006810b001e2a640ab800501c60b8c2f980770092002c49d80e0800b00040078a99002201b400b80070152566411f821703ee58bc1d1810d017a0012003c001000e1b1c00b84d1001e2a640b3816502ae053c004800d00da004c2cc82d9039e040c00a824f00ce0a3c33b4015801e2a640ab8009001a0d7c1478072801f00040a7800302aa0024006810b000e01b400b801909a21b1c0078101018a0d3400a80a929f6004c2cc81cf010602140184015800200240068019001e03141a68101000e1b1c001815502165664041801500610066004800d0022005c0718025017100560428a70801f00240068007002e146c06b82d13242019a004c001002a005c008800302aa01d400380090eb24b7c171835b0b661d24acc88cf001602a49b5878327d623dc39c81570229002600080170022000c0aa8075000e134400c874911a221d400485990d661b9a004c001001e005c008800302aa01d400c8749119e4dac0a7801500da08fc05493eb003a073c004401d8002003c008800302aa01d400c8749119e4bd408a815702ca059c16c801d04b60894a3a401d800e005c00e827525be19da00ec015000e4b7c2d4400f8002005c008800302aa01d400c874911a221d400a800700da1acc9d68599047e02a4007811502ca059c16c835f04ea162200cc015002e001c40d835b0d6600644688875275a12fc2c4401980020d6c00a881b06aa053c03693a500320d7c153972b0502033406783c1061a073200ac001002e0044001815500ea001c03686b7003e599c00a8749274a0d541ad813906be2e2cc1782772906208400e401580021adc003806d002e234446788750f164eb4a7d8014803f000400181550d6e005c0088075000e007c09c8749119e1e2ca7d80a92b32012c538401f8002000c0aa86b7002201d4003806d06c2007c00e827703ba198c5389665117a18cc998401f8022002c025401d80020044001815500ea22bc456878b25aa53144e0401980020044001815500ea4e943a2835f0c6e) (q (ReplayFast.packedGroup 3 0x2e0018001000a166497d814f041604f403681930c0e002400686cb00c206ac3db83f100160d3c195845b00061da42c485ab03921bb4266856080170034365836108b616242d581ad0ac63862004c00100c200241eb946f1041002600086b700c20024005948516c5002e001800100c206ac09e870f0062306400d841106560a7458740098002000c35b81ab027a0024005890106aa0d3c19594850106006c55a400b85c61adc6d1948501061b2cb9940098d6e521400180c516d22a0c2b086cb099a1232003c09101510016000806d000600040a78599000a001c0ff81930aae181c0048157001600342d9858b2aaa) (ReplayFast.packedGroup 1 0x4001800500da04f408240058006000400380030002001497d814f0b3201b409e820b0356064c30380090016164c2db89010e75)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38851 : (runProg 6 (evenMask 217) (s38851,get4 s38851 0) p38851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h47 h64 h78 h91 h93 h94 h96 h103 h104 h106 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38851 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7200,(R u1 Z5 1)⟩,⟨(R u4 Z980 4),Z4648,(R (R Z7686 u47 47) u64 64),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5813,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2750 117),(R (R Z6692 u47 47) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3787,(R Z7319 u64 64),(R u68 Z170 68)⟩,⟨Z1151,(R Z5106 u93 93),(R Z7788 u47 47),Z1151⟩,⟨(R u121 Z2128 121),Z5982,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),(R Z6860 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4175,(R Z7448 u94 94),(R u65 Z418 65)⟩,⟨(R u91 Z1369 91),Z5257,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2316 u47 47),Z6246,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3093,(R Z6976 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z707 15),(R Z4418 u93 93),Z7544,(R u15 Z707 15)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R Z5575 u93 93) u114 114),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2635,Z6486,Z2635,Z2635⟩,⟨Z3317,(R Z7094 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7238 u94 94),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z4678 u114 114),(R (R Z7719 u104 104) u110 110),(R u68 Z1016 68)⟩,⟨Z1969,Z5830,Z1969,Z1969⟩,⟨(R u117 Z2783 117),(R Z6758 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3832,(R Z7364 u104 104),(R u65 Z214 65)⟩,⟨Z1169,Z5137,(R (R Z7819 u104 104) u110 110),Z1169⟩,⟨Z2198,Z6042,Z2198,Z2198⟩,⟨(R u121 Z2940 121),(R Z6883 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z506 15),Z4223,(R Z7467 u64 64),(R u15 Z506 15)⟩,⟨(R u91 Z1389 91),Z5297,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6306,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7004,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4496,(R (R Z7593 u94 94) u110 110),(R (R Z784 u14 14) u32 32)⟩,⟨(R u106 Z1743 106),Z5677,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2671,(R Z6541 u94 94),Z2671,Z2671⟩,⟨Z3375,(R (R Z7131 u94 94) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3718,(R Z7261 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z4702,(R (R Z7738 u47 47) u94 94),Z1076⟩,⟨(R (R u103 Z2026 103) u104 104),Z5846,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u117 Z2843 117),(R Z6800 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z277,Z3875,(R Z7397 u64 64),Z277⟩,⟨(R Z1206 u32 32),Z5176,(R (R Z7843 u47 47) u110 110),(R Z1206 u32 32)⟩,⟨Z2236,Z6110,Z2236,Z2236⟩,⟨Z2999,(R Z6913 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),Z4249,(R Z7486 u47 47),(R u68 Z574 68)⟩,⟨Z1469,(R Z5523 u93 93),Z1469,Z1469⟩,⟨Z2469,Z6360,Z2469,Z2469⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7031 u47 47) u110 110),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z859,(R Z4598 u114 114),(R Z7633 u94 94),Z859⟩,⟨(R u103 Z1803 103),(R Z5694 u114 114),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2701,(R Z6578 u104 104),Z2701,Z2701⟩,⟨Z3460,(R (R Z7160 u47 47) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3743,(R (R Z7287 u47 47) u110 110),(R u4 Z154 4)⟩,⟨(R Z1123 u94 94),Z4726,(R Z7761 u94 94),(R Z1123 u94 94)⟩,⟨Z2056,(R Z5862 u114 114),Z2056,Z2056⟩,⟨Z2892,Z6831,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z347 4),Z3971,(R Z7428 u104 104),(R u4 Z347 4)⟩,⟨Z1235,Z5192,Z1235,Z1235⟩,⟨(R Z2268 u42 42),Z6186,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6936 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4396 u93 93),(R Z7521 u64 64),(R u15 Z615 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5559 u93 93),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R (R Z2506 u104 104) u110 110),Z6418,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨(R u96 Z3294 96),Z7070,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R Z943 u27 27),(R Z4626 u114 114),(R Z7659 u64 64),(R Z943 u27 27)⟩,⟨(R u68 Z1853 68),Z5793,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),(R Z6650 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3531,(R Z7184 u110 110),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R Z7209 u104 104),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),Z4656,(R (R Z7693 u94 94) u110 110),(R u4 Z987 4)⟩,⟨Z1926,(R Z5817 u114 114),Z1926,Z1926⟩,⟨(R u53 Z2754 53),(R Z6702 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3800,Z7334,(R u68 Z174 68)⟩,⟨Z1155,(R Z5110 u93 93),(R Z7792 u110 110),Z1155⟩,⟨(R u106 Z2176 106),Z5998,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2927 57),(R Z6869 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4180,(R (R Z7452 u64 64) u94 94),(R u65 Z427 65)⟩,⟨(R u91 Z1374 91),Z5283,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2321 u47 47),(R Z6270 u104 104),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3097,(R Z6986 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z713 15),Z4478,(R Z7555 u104 104),(R u15 Z713 15)⟩,⟨(R u1 Z1663 1),(R Z5579 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,(R Z6494 u94 94),Z2647,Z2647⟩,⟨Z3327,(R Z7112 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R Z7247 u64 64),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R Z4684 u114 114),(R Z7726 u64 64),(R u53 Z1032 53)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5834,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2805 u114 114),Z6779,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨Z228,Z3840,Z7368,Z228⟩,⟨Z1177,Z5163,(R Z7828 u110 110),Z1177⟩,⟨(R Z2215 u47 47),(R Z6062 u94 94),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2944 121),(R Z6898 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4228,(R Z7473 u64 64),(R Z541 u79 79)⟩,⟨(R u91 Z1393 91),(R Z5301 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u103 Z2429 103),Z6322,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3175,(R Z7008 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z799 78),Z4501,(R Z7602 u47 47),(R u78 Z799 78)⟩,⟨Z1773,Z5682,Z1773,Z1773⟩,⟨Z2680,(R Z6549 u94 94),Z2680,Z2680⟩,⟨Z3382,(R Z7135 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3725,Z7265,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,Z4709,(R (R Z7745 u47 47) u94 94),Z1090⟩,⟨Z2041,Z5850,Z2041,Z2041⟩,⟨(R u117 Z2847 117),Z6804,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3879,(R Z7405 u104 104),(R Z304 u39 39)⟩,⟨Z1212,(R Z5180 u114 114),(R (R Z7847 u47 47) u64 64),Z1212⟩,⟨Z2240,(R Z6129 u94 94),Z2240,Z2240⟩,⟨(R u57 Z3010 57),Z6917,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4374 u93 93),(R Z7500 u64 64),(R u68 Z583 68)⟩,⟨Z1473,(R Z5527 u93 93),Z1473,Z1473⟩,⟨(R (R Z2478 u47 47) u64 64),Z6374,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7036 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u26 Z882 26),Z4606,(R Z7643 u94 94),(R u26 Z882 26)⟩,⟨Z1818,Z5698,Z1818,Z1818⟩,⟨(R Z2714 u114 114),(R Z6606 u104 104),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3471,(R (R Z7169 u64 64) u110 110),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3759,(R (R Z7291 u47 47) u64 64),(R u4 Z158 4)⟩,⟨(R Z1127 u94 94),Z4731,(R (R (R Z7765 u64 64) u94 94) u110 110),(R Z1127 u94 94)⟩,⟨(R u57 Z2099 57),Z5866,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2900,(R Z6838 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z361 68),Z4142,Z7432,(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5228 u93 93),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2272 106),(R Z6196 u94 94),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3074 u64 64),(R Z6940 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4402 u93 93),(R Z7526 u94 94),(R (R Z651 u79 79) u93 93)⟩,⟨(R u96 Z1637 96),(R Z5563 u93 93),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6442,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3298,Z7077,Z3298,Z3298⟩⟩,⟨⟨(R u91 Z948 91),Z4634,(R Z7672 u64 64),(R u91 Z948 91)⟩,⟨(R u68 Z1864 68),Z5799,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),(R (R Z6662 u47 47) u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3546,Z7188,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3609,(R Z7224 u47 47),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),Z4665,(R Z7701 u110 110),(R u68 Z1002 68)⟩,⟨Z1933,Z5821,Z1933,Z1933⟩,⟨(R u53 Z2758 53),(R Z6725 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3806,(R Z7350 u47 47),(R u1 Z181 1)⟩,⟨Z1160,(R Z5114 u93 93),(R Z7796 u64 64),Z1160⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6020 u47 47),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2931 121),(R (R Z6873 u64 64) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z436,Z4188,(R Z7458 u47 47),Z436⟩,⟨(R u91 Z1378 91),Z5288,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2344 u110 110),Z6286,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3101,(R Z6992 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z722 15),Z4484,(R (R Z7563 u64 64) u110 110),(R u15 Z722 15)⟩,⟨(R u65 Z1700 65),(R Z5583 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z6514,Z2661,Z2661⟩,⟨Z3351,(R Z7117 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3677,(R (R Z7251 u94 94) u104 104),Z35⟩,⟨(R u53 Z1041 53),(R Z4690 u114 114),(R Z7730 u47 47),(R u53 Z1041 53)⟩,⟨(R u103 Z2016 103),(R Z5838 u114 114),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2810 53),(R Z6787 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3860,(R Z7386 u104 104),(R Z254 u14 14)⟩,⟨Z1181,Z5167,(R (R Z7834 u47 47) u104 104),Z1181⟩,⟨Z2221,Z6082,Z2221,Z2221⟩,⟨(R u57 Z2948 57),Z6904,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4238,(R Z7477 u104 104),(R u4 Z554 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5305,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u103 Z2438 103),(R Z6340 u47 47),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3180 u64 64),(R Z7021 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4506,(R Z7617 u64 64),(R u1 Z814 1)⟩,⟨Z1789,Z5686,Z1789,Z1789⟩,⟨Z2689,(R (R Z6557 u47 47) u94 94),Z2689,Z2689⟩,⟨Z3415,Z7143,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3730,(R Z7274 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,Z4717,(R (R Z7753 u64 64) u94 94),Z1101⟩,⟨Z2046,(R Z5854 u114 114),Z2046,Z2046⟩,⟨Z2869,(R Z6817 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z328 u79 79),Z3883,(R Z7410 u64 64),(R Z328 u79 79)⟩,⟨(R u96 Z1219 96),Z5184,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2248,(R Z6146 u104 104),Z2248,Z2248⟩,⟨(R u121 Z3027 121),Z6924,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4387 u93 93),Z7507,(R u68 Z590 68)⟩,⟨(R u26 Z1518 26),(R Z5531 u93 93),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2487,(R Z6390 u47 47),Z2487,Z2487⟩,⟨Z3244,Z7044,Z3244,Z3244⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4611,(R Z7647 u94 94),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1828 4),Z5702,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2718 u114 114),(R Z6626 u64 64),(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3489,Z7173,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3775,Z7299,(R u68 Z162 68)⟩,⟨Z1131,Z5066,(R Z7779 u47 47),Z1131⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5870,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2908 u104 104),(R (R Z6844 u94 94) u110 110),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z372 68),Z4158,Z7437,(R u68 Z372 68)⟩,⟨(R u26 Z1299 26),(R Z5232 u93 93),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u106 Z2279 106),Z6214,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3084,Z6944,Z3084,Z3084⟩⟩,⟨⟨(R u78 Z689 78),(R Z4407 u93 93),(R (R Z7530 u64 64) u94 94),(R u78 Z689 78)⟩,⟨(R u96 Z1641 96),(R Z5567 u93 93),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2576,(R Z6453 u94 94),Z2576,Z2576⟩,⟨Z3304,Z7083,Z3304,Z3304⟩⟩,⟨⟨Z956,Z4640,(R Z7676 u104 104),Z956⟩,⟨(R u53 Z1879 53),(R Z5805 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),(R (R Z6672 u64 64) u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3563,(R Z7192 u94 94),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7229,(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z4671,(R Z7706 u104 104),(R u68 Z1010 68)⟩,⟨Z1942,(R Z5825 u114 114),Z1942,Z1942⟩,⟨(R u53 Z2762 53),(R Z6738 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3827,(R Z7357 u94 94),(R u65 Z207 65)⟩,⟨Z1164,(R Z5132 u114 114),(R (R Z7812 u47 47) u110 110),Z1164⟩,⟨(R (R u106 Z2187 106) u110 110),Z6030,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2935 121),(R (R Z6878 u47 47) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4208,(R Z7462 u104 104),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1385 91),(R Z5292 u114 114),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2350,Z6297,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6998 u47 47) u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4490 u114 114),Z7576,(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1734 u42 42),Z5672,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2666,(R Z6532 u64 64),Z2666,Z2666⟩,⟨Z3357,(R Z7125 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3694,(R Z7255 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z4696,(R Z7734 u94 94),(R u117 Z1059 117)⟩,⟨(R u103 Z2022 103),(R Z5842 u114 114),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2833 117),(R Z6792 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z264,Z3866,(R (R Z7392 u47 47) u110 110),Z264⟩,⟨Z1192,Z5171,(R (R Z7838 u104 104) u110 110),Z1192⟩,⟨Z2225,(R Z6098 u64 64),Z2225,Z2225⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6909,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4243,(R Z7482 u64 64),(R u4 Z561 4)⟩,⟨(R u91 Z1429 91),Z5309,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2450 u79 79),(R Z6348 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3205 u110 110),(R (R Z7026 u64 64) u104 104),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u65 Z845 65),Z4590,Z7625,(R u65 Z845 65)⟩,⟨(R u103 Z1796 103),Z5690,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2697,(R Z6562 u94 94),Z2697,Z2697⟩,⟨Z3422,(R Z7151 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3737,(R Z7281 u104 104),(R u4 Z146 4)⟩,⟨Z1114,Z4721,(R (R Z7757 u94 94) u104 104),Z1114⟩,⟨(R Z2052 u39 39),(R Z5858 u114 114),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2881 u64 64),Z6824,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3907,Z7423,(R u4 Z340 4)⟩,⟨Z1224,Z5188,Z1224,Z1224⟩,⟨(R Z2263 u42 42),(R Z6166 u64 64),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z3037 121),(R Z6929 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4391 u93 93),Z7513,(R u15 Z611 15)⟩,⟨Z1568,(R Z5555 u93 93),Z1568,Z1568⟩,⟨(R (R Z2502 u104 104) u110 110),Z6402,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3259,Z7051,Z3259,Z3259⟩⟩,⟨⟨Z930,Z4618,(R (R Z7651 u64 64) u94 94),Z930⟩,⟨(R u4 Z1836 4),Z5706,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),(R Z6638 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3505,Z7180,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3782,(R Z7303 u110 110),(R u68 Z166 68)⟩,⟨Z1137,Z5070,(R (R Z7784 u47 47) u104 104),Z1137⟩,⟨(R u121 Z2121 121),Z5954,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),(R Z6850 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4170,(R Z7443 u64 64),(R u1 Z389 1)⟩,⟨(R u26 Z1310 26),Z5250,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u106 Z2284 106),Z6226,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3089,(R Z6970 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z4414 u93 93),(R Z7538 u64 64),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u96 Z1651 96),(R Z5571 u93 93),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2585,Z6466,Z2585,Z2585⟩,⟨(R u96 Z3308 96),(R Z7089 u104 104),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨Z970,Z4644,(R Z7681 u64 64),Z970⟩,⟨(R u117 Z1905 117),Z5809,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2745 117),Z6682,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3583,(R Z7196 u104 104),Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R Z7201 u64 64),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),(R Z4650 u114 114),(R Z7687 u64 64),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),Z5814,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),(R Z6694 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3789,(R Z7329 u47 47),(R u68 Z171 68)⟩,⟨Z1152,(R Z5107 u93 93),Z7789,Z1152⟩,⟨(R u106 Z2164 106),Z5986,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2921 57),Z6861,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4176,(R (R Z7449 u94 94) u110 110),(R u65 Z421 65)⟩,⟨(R u91 Z1370 91),Z5277,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2318 u47 47),Z6250,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3094,(R Z6978 u110 110),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z708 15),(R Z4419 u93 93),(R Z7545 u64 64),(R u15 Z708 15)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R (R Z5576 u93 93) u114 114),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2639,(R Z6490 u64 64),Z2639,Z2639⟩,⟨Z3319,(R Z7106 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,(R Z7242 u104 104),(R u65 Z28 65)⟩,⟨Z1018,(R Z4679 u114 114),(R (R Z7720 u47 47) u104 104),Z1018⟩,⟨(R (R Z1971 u104 104) u110 110),Z5831,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 Z2787 117),(R Z6761 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3833,Z7365,(R u65 Z218 65)⟩,⟨Z1172,Z5157,(R (R Z7822 u64 64) u104 104),Z1172⟩,⟨(R Z2210 u47 47),Z6046,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2941 121),Z6884,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4224,(R Z7468 u104 104),(R Z517 u27 27)⟩,⟨(R u91 Z1390 91),(R Z5298 u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z6309 u94 94),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7005 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4498,(R (R Z7594 u47 47) u94 94),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u106 Z1749 106),Z5678,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2673,(R Z6542 u94 94),Z2673,Z2673⟩,⟨Z3376,(R Z7132 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7262 u47 47),Z88⟩,⟨Z1079,Z4704,(R Z7739 u94 94),Z1079⟩,⟨(R (R u103 Z2027 103) u104 104),Z5847,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6801,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z281,Z3876,Z7399,Z281⟩,⟨(R Z1207 u32 32),Z5177,(R Z7844 u110 110),(R Z1207 u32 32)⟩,⟨Z2237,Z6114,Z2237,Z2237⟩,⟨(R u57 Z3000 57),(R Z6914 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4250,(R (R Z7487 u47 47) u64 64),(R u68 Z577 68)⟩,⟨Z1470,(R Z5524 u93 93),Z1470,Z1470⟩,⟨Z2472,(R Z6361 u94 94),Z2472,Z2472⟩,⟨Z3211,(R Z7032 u110 110),Z3211,Z3211⟩⟩,⟨⟨Z864,(R Z4600 u114 114),(R Z7640 u47 47),Z864⟩,⟨Z1805,(R Z5695 u114 114),Z1805,Z1805⟩,⟨Z2709,(R Z6592 u47 47),Z2709,Z2709⟩,⟨Z3465,(R (R Z7162 u64 64) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3746,(R Z7288 u110 110),(R u4 Z155 4)⟩,⟨(R Z1124 u94 94),Z4728,(R (R Z7762 u64 64) u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z5863,Z2083,Z2083⟩,⟨Z2894,(R Z6833 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z351 4),Z4122,Z7429,(R u4 Z351 4)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5223 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u106 Z2269 106),Z6190,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3052,Z6937,Z3052,Z3052⟩⟩,⟨⟨Z618,(R (R Z4398 u93 93) u114 114),(R Z7522 u94 94),Z618⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z5560 u93 93) u114 114),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6426 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3295,Z7071,Z3295,Z3295⟩⟩,⟨⟨Z944,(R Z4628 u114 114),(R Z7661 u104 104),Z944⟩,⟨(R u68 Z1854 68),Z5794,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),(R Z6652 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3534,(R Z7185 u47 47),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3599,(R Z7212 u47 47),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z4658,(R (R Z7694 u47 47) u94 94),(R u4 Z989 4)⟩,⟨Z1928,Z5818,Z1928,Z1928⟩,⟨(R u53 Z2755 53),(R Z6704 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z175,Z3801,(R Z7340 u47 47),Z175⟩,⟨Z1156,(R Z5111 u93 93),(R (R Z7793 u64 64) u110 110),Z1156⟩,⟨(R u106 Z2177 106),(R Z6006 u104 104),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2928 57),(R (R Z6870 u104 104) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4182,(R Z7455 u104 104),(R u65 Z428 65)⟩,⟨(R u91 Z1375 91),Z5284,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2334,Z6274,Z2334,Z2334⟩,⟨Z3098,(R Z6989 u47 47),Z3098,Z3098⟩⟩,⟨⟨(R u15 Z716 15),Z4479,(R Z7560 u64 64),(R u15 Z716 15)⟩,⟨(R u65 Z1689 65),(R Z5580 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6502,Z2649,Z2649⟩,⟨Z3331,(R Z7114 u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R Z7248 u94 94),(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),(R Z4685 u114 114),(R (R Z7727 u47 47) u110 110),(R u53 Z1036 53)⟩,⟨(R Z1975 u110 110),Z5835,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2806,Z6781,Z2806,Z2806⟩⟩,⟨⟨(R Z249 u14 14),Z3854,(R Z7369 u64 64),(R Z249 u14 14)⟩,⟨Z1178,Z5164,(R (R Z7829 u64 64) u110 110),Z1178⟩,⟨Z2216,Z6070,Z2216,Z2216⟩,⟨(R u121 Z2945 121),(R Z6900 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,(R Z4230 u114 114),(R Z7474 u104 104),Z546⟩,⟨Z1394,(R Z5302 u114 114),Z1394,Z1394⟩,⟨(R u103 Z2432 103),(R Z6326 u104 104),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3177,(R Z7010 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4502,(R Z7604 u64 64),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1779,Z5683,Z1779,Z1779⟩,⟨Z2681,(R Z6550 u94 94),Z2681,Z2681⟩,⟨Z3385,(R (R Z7136 u64 64) u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3726,(R Z7266 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,Z4711,(R Z7746 u94 94),Z1093⟩,⟨Z2042,Z5851,Z2042,Z2042⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6805 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u103 Z311 103),Z3880,(R Z7407 u110 110),(R u103 Z311 103)⟩,⟨(R u96 Z1213 96),(R Z5181 u114 114),(R (R Z7849 u47 47) u110 110),(R u96 Z1213 96)⟩,⟨Z2241,(R Z6130 u94 94),Z2241,Z2241⟩,⟨(R u57 Z3011 57),Z6920,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4376 u93 93),Z7501,(R u68 Z586 68)⟩,⟨(R u26 Z1505 26),(R Z5528 u93 93),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6378 u104 104),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7038,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z887,Z4607,(R Z7644 u94 94),Z887⟩,⟨(R u4 Z1822 4),Z5699,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2715 u114 114),(R Z6614 u110 110),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3472,(R Z7170 u47 47),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3760,(R Z7292 u64 64),(R u68 Z159 68)⟩,⟨(R Z1128 u94 94),Z4732,(R (R Z7766 u47 47) u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2100 57),Z5867,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2903,(R Z6839 u94 94),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z365 68),Z4143,(R Z7433 u64 64),(R u68 Z365 68)⟩,⟨(R u26 Z1289 26),(R (R Z5229 u93 93) u114 114),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2274,Z6202,Z2274,Z2274⟩,⟨(R Z3075 u64 64),Z6941,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4403 u93 93),(R (R Z7527 u94 94) u110 110),(R u78 Z679 78)⟩,⟨(R u96 Z1638 96),(R Z5564 u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6446 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u96 Z3299 96),(R Z7079 u47 47),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z950,Z4636,(R Z7673 u104 104),Z950⟩,⟨(R Z1865 u104 104),Z5800,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2738 117),(R (R Z6664 u47 47) u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3547,Z7189,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R Z7226 u64 64),(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),Z4666,(R Z7702 u47 47),(R u68 Z1004 68)⟩,⟨Z1935,Z5822,Z1935,Z1935⟩,⟨(R u53 Z2759 53),(R Z6730 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3809,(R Z7352 u64 64),(R u1 Z186 1)⟩,⟨Z1161,Z5129,(R (R Z7805 u47 47) u104 104),Z1161⟩,⟨(R (R u106 Z2184 106) u110 110),Z6022,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2932 121),(R Z6874 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z440,(R Z4198 u93 93),Z7459,Z440⟩,⟨(R u91 Z1379 91),Z5289,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2345 u110 110),(R Z6292 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3102,(R (R Z6995 u94 94) u104 104),Z3102,Z3102⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),Z4486,(R (R Z7565 u47 47) u64 64),(R (R u15 Z727 15) u47 47)⟩,⟨Z1706,(R Z5584 u93 93),Z1706,Z1706⟩,⟨Z2662,(R Z6518 u110 110),Z2662,Z2662⟩,⟨Z3352,Z7119,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3690,(R Z7252 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4692 u114 114),(R (R Z7731 u47 47) u64 64),(R u53 Z1043 53)⟩,⟨(R u103 Z2018 103),(R Z5839 u114 114),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2817 53),Z6788,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3861,(R (R Z7387 u64 64) u104 104),(R u78 Z256 78)⟩,⟨Z1182,Z5168,(R Z7835 u104 104),Z1182⟩,⟨Z2222,(R Z6086 u110 110),Z2222,Z2222⟩,⟨(R u57 (R u26 Z2950 26) 57),Z6905,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4239,(R (R Z7478 u64 64) u104 104),(R u4 Z555 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5306,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2439,Z6341,Z2439,Z2439⟩,⟨(R Z3181 u64 64),(R Z7022 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4508,(R (R Z7619 u104 104) u110 110),(R u1 Z825 1)⟩,⟨(R Z1790 u39 39),(R Z5687 u114 114),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2690,(R (R Z6558 u47 47) u94 94),Z2690,Z2690⟩,⟨Z3417,(R Z7144 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3732,(R Z7275 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,Z4718,(R (R Z7754 u94 94) u104 104),Z1103⟩,⟨Z2047,(R Z5855 u114 114),Z2047,Z2047⟩,⟨Z2875,(R Z6819 u94 94),Z2875,Z2875⟩⟩,⟨⟨Z334,Z3884,(R Z7420 u47 47),Z334⟩,⟨Z1221,Z5185,Z1221,Z1221⟩,⟨Z2252,(R Z6154 u110 110),Z2252,Z2252⟩,⟨(R u121 Z3028 121),Z6925,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4388 u93 93),(R Z7509 u47 47),(R u68 Z592 68)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5551 u93 93),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2490,Z6394,Z2490,Z2490⟩,⟨Z3245,(R Z7047 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z4612,(R (R Z7648 u94 94) u110 110),(R (R Z916 u90 90) u114 114)⟩,⟨(R u4 Z1831 4),Z5703,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),(R Z6628 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3498,Z7176,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3776,Z7300,(R u68 Z163 68)⟩,⟨Z1132,(R Z5067 u114 114),(R Z7781 u64 64),Z1132⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5871,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2909 u104 104),(R (R Z6845 u47 47) u94 94),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z377 68),Z4164,(R Z7438 u104 104),(R u68 Z377 68)⟩,⟨(R u26 Z1300 26),(R Z5233 u93 93),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u106 Z2280 106),(R Z6218 u110 110),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3085,(R Z6945 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4408 u93 93),(R Z7533 u104 104),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1642 96),(R Z5568 u93 93),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2579,(R Z6454 u94 94),Z2579,Z2579⟩,⟨(R u96 Z3305 96),Z7084,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u91 Z958 91),Z4641,(R (R Z7677 u64 64) u104 104),(R u91 Z958 91)⟩,⟨(R u53 Z1888 53),(R Z5806 u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),(R Z6674 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3566,Z7193,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7234 u110 110),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),Z4672,(R Z7708 u110 110),(R u68 Z1012 68)⟩,⟨Z1945,(R Z5826 u114 114),Z1945,Z1945⟩,⟨(R u53 Z2763 53),(R Z6747 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3828,(R (R Z7359 u47 47) u94 94),(R u65 Z208 65)⟩,⟨Z1165,Z5134,(R (R Z7814 u64 64) u110 110),Z1165⟩,⟨(R (R u106 Z2188 106) u110 110),Z6034,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2936 121),(R Z6879 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4218,(R Z7464 u110 110),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 Z1386 91),Z5294,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2351,Z6298,Z2351,Z2351⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6999 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z758,(R Z4491 u114 114),(R Z7577 u64 64),Z758⟩,⟨(R Z1736 u42 42),Z5673,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2667,(R Z6533 u94 94),Z2667,Z2667⟩,⟨Z3359,Z7126,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3696,(R (R Z7256 u64 64) u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),Z4698,(R (R Z7735 u94 94) u104 104),(R u117 Z1062 117)⟩,⟨(R u103 Z2023 103),Z5843,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2834 117),(R Z6796 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3868,(R (R Z7394 u64 64) u110 110),(R u78 Z268 78)⟩,⟨Z1198,(R Z5172 u114 114),(R (R (R Z7839 u64 64) u104 104) u110 110),Z1198⟩,⟨Z2228,(R Z6100 u64 64),Z2228,Z2228⟩,⟨(R u121 Z2973 121),Z6910,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4244,(R (R Z7483 u47 47) u110 110),(R u4 Z563 4)⟩,⟨(R u96 Z1438 96),Z5310,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2454,Z6350,Z2454,Z2454⟩,⟨(R Z3206 u94 94),(R Z7027 u110 110),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u65 Z849 65),Z4592,(R (R Z7627 u47 47) u110 110),(R u65 Z849 65)⟩,⟨(R u103 Z1797 103),Z5691,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2698,(R (R Z6565 u64 64) u94 94),Z2698,Z2698⟩,⟨Z3424,(R Z7155 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3738,(R (R Z7282 u64 64) u104 104),(R u4 Z149 4)⟩,⟨Z1115,Z4722,(R (R (R Z7758 u64 64) u94 94) u104 104),Z1115⟩,⟨(R Z2053 u39 39),(R Z5859 u114 114),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2883 u64 64),(R Z6825 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z3926,(R Z7424 u94 94),(R u4 Z341 4)⟩,⟨(R u96 Z1226 96),Z5189,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2264 u42 42),(R Z6168 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6930,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4392 u93 93),(R Z7516 u104 104),(R u15 Z612 15)⟩,⟨(R u15 Z1569 15),(R Z5556 u93 93),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2503 u110 110),Z6406,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3260,(R Z7052 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R Z938 u27 27),Z4620,(R Z7654 u104 104),(R Z938 u27 27)⟩,⟨(R u4 Z1837 4),Z5707,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2727 53),(R Z6640 u110 110),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3506,Z7181,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3783,(R Z7304 u47 47),(R u68 Z167 68)⟩,⟨Z1138,Z5071,(R Z7785 u104 104),Z1138⟩,⟨(R u121 Z2123 121),Z5962,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2916 57),(R Z6853 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4171,(R Z7444 u94 94),(R u1 Z392 1)⟩,⟨(R u26 Z1311 26),Z5251,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2285,(R Z6232 u64 64),Z2285,Z2285⟩,⟨Z3090,Z6971,Z3090,Z3090⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4415 u93 93),(R Z7540 u104 104),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u96 Z1652 96),(R (R Z5572 u93 93) u114 114),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2613,(R Z6470 u104 104),Z2613,Z2613⟩,⟨(R u96 Z3309 96),(R Z7091 u110 110),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨(R u4 Z973 4),Z4645,(R (R Z7682 u47 47) u110 110),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),Z5810,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),(R Z6686 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3585,Z7197,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,Z7204,(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R Z4652 u114 114),(R Z7688 u94 94),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z5815,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),(R (R Z6698 u64 64) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3794,(R Z7331 u64 64),(R u68 Z172 68)⟩,⟨Z1153,(R Z5108 u93 93),(R Z7790 u64 64),Z1153⟩,⟨(R u106 Z2166 106),(R Z5989 u94 94),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2922 57),(R Z6862 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4178,(R (R Z7450 u47 47) u94 94),(R u65 Z422 65)⟩,⟨(R u91 Z1372 91),Z5278,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2319 u47 47),(R Z6253 u94 94),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3095,(R Z6979 u47 47),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z710 15),(R Z4420 u93 93),(R Z7549 u47 47),(R u15 Z710 15)⟩,⟨(R u96 Z1657 96),(R Z5577 u93 93),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2645,(R Z6492 u64 64),Z2645,Z2645⟩,⟨Z3321,Z7107,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R Z7245 u47 47),(R u65 Z29 65)⟩,⟨Z1023,(R Z4680 u114 114),(R Z7721 u104 104),Z1023⟩,⟨(R (R Z1972 u104 104) u110 110),Z5832,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 Z2788 117),(R Z6763 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3835,(R Z7366 u110 110),(R u65 Z219 65)⟩,⟨Z1175,(R Z5159 u114 114),(R Z7824 u47 47),Z1175⟩,⟨(R Z2212 u47 47),Z6058,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2942 121),Z6892,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4226,(R Z7471 u47 47),(R u91 Z529 91)⟩,⟨(R u91 Z1391 91),(R Z5299 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z6310 u94 94),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7006 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z797 78),Z4499,(R Z7595 u94 94),(R u78 Z797 78)⟩,⟨(R Z1761 u114 114),Z5679,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2677,(R (R Z6545 u94 94) u104 104),Z2677,Z2677⟩,⟨Z3378,(R (R Z7133 u94 94) u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3721,Z7263,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,Z4706,(R (R Z7740 u64 64) u94 94),Z1087⟩,⟨(R (R u103 Z2028 103) u104 104),Z5848,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u117 Z2845 117),(R Z6802 u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3877,Z7400,(R u15 Z289 15)⟩,⟨(R Z1208 u32 32),(R Z5178 u114 114),(R (R Z7845 u64 64) u110 110),(R Z1208 u32 32)⟩,⟨Z2238,Z6122,Z2238,Z2238⟩,⟨(R u57 Z3001 57),Z6915,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4251,(R Z7488 u64 64),(R u68 Z580 68)⟩,⟨Z1471,(R Z5525 u93 93),Z1471,Z1471⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6362 u94 94),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7033 u64 64) u110 110),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u26 Z873 26),Z4602,Z7641,(R u26 Z873 26)⟩,⟨(R u103 Z1808 103),(R Z5696 u114 114),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2710,Z6594,Z2710,Z2710⟩,⟨Z3469,(R Z7166 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,(R (R Z7289 u64 64) u110 110),(R u4 Z156 4)⟩,⟨Z1125,Z4729,(R (R (R Z7763 u47 47) u94 94) u110 110),Z1125⟩,⟨(R u57 Z2095 57),Z5864,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2896,(R Z6835 u110 110),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z352 4),Z4124,(R Z7430 u110 110),(R u4 Z352 4)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5226 u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u106 Z2270 106),(R Z6193 u94 94),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3072,Z6938,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4400 u93 93) u114 114),(R Z7523 u94 94),(R u78 Z632 78)⟩,⟨(R u96 Z1588 96),(R Z5561 u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6430,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3296,(R Z7072 u94 94),Z3296,Z3296⟩⟩,⟨⟨(R u91 Z945 91),Z4630,(R Z7663 u110 110),(R u91 Z945 91)⟩,⟨(R u68 Z1859 68),Z5795,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),(R Z6654 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3536,Z7186,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3601,(R Z7214 u64 64),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z4659,(R Z7695 u94 94),(R u4 Z990 4)⟩,⟨Z1929,Z5819,Z1929,Z1929⟩,⟨(R u53 Z2756 53),(R (R Z6708 u47 47) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3803,(R Z7342 u64 64),(R u1 Z176 1)⟩,⟨Z1157,(R Z5112 u93 93),(R Z7794 u47 47),Z1157⟩,⟨(R u106 Z2178 106),(R Z6014 u110 110),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2929 57),(R (R Z6871 u47 47) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4186,Z7456,(R u65 Z430 65)⟩,⟨(R u91 Z1376 91),Z5285,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2336,(R Z6278 u110 110),Z2336,Z2336⟩,⟨Z3099,Z6990,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z717 15),Z4480,(R (R Z7561 u47 47) u110 110),(R u15 Z717 15)⟩,⟨(R u65 Z1692 65),(R Z5581 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6506,Z2658,Z2658⟩,⟨Z3337,(R Z7115 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R Z7249 u94 94),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z4686 u114 114),(R Z7728 u110 110),(R u53 Z1038 53)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5836,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u53 Z2807 53),(R Z6783 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3858,(R Z7380 u47 47),(R Z250 u14 14)⟩,⟨Z1179,Z5165,(R Z7830 u47 47),Z1179⟩,⟨Z2219,Z6074,Z2219,Z2219⟩,⟨Z2946,Z6901,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),(R Z4232 u114 114),(R (R Z7475 u104 104) u110 110),(R u4 Z548 4)⟩,⟨(R u26 Z1409 26),Z5303,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2433,Z6330,Z2433,Z2433⟩,⟨Z3178,Z7014,Z3178,Z3178⟩⟩,⟨⟨(R u96 Z803 96),Z4503,(R Z7609 u47 47),(R u96 Z803 96)⟩,⟨(R Z1787 u39 39),Z5684,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2683,(R (R Z6553 u94 94) u110 110),Z2683,Z2683⟩,⟨Z3412,(R Z7139 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3727,(R Z7269 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,Z4714,(R (R Z7747 u64 64) u94 94),Z1098⟩,⟨Z2044,Z5852,Z2044,Z2044⟩,⟨Z2859,(R Z6814 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u103 Z317 103),Z3881,(R Z7408 u47 47),(R u103 Z317 103)⟩,⟨(R u96 Z1216 96),(R Z5182 u114 114),(R (R (R Z7850 u47 47) u64 64) u110 110),(R u96 Z1216 96)⟩,⟨Z2242,Z6138,Z2242,Z2242⟩,⟨(R u57 Z3013 57),(R Z6922 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4385 u93 93),(R Z7502 u94 94),(R u68 Z587 68)⟩,⟨(R u26 Z1507 26),(R Z5529 u93 93),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2480 u64 64),Z6382,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R Z3237 u47 47),Z7042,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z911 u90 90),Z4608,(R Z7645 u94 94),(R Z911 u90 90)⟩,⟨(R u4 Z1825 4),Z5700,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2716 u114 114),(R Z6618 u47 47),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3473,(R (R Z7171 u47 47) u64 64),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3762,(R Z7297 u94 94),(R u68 Z160 68)⟩,⟨Z1129,(R Z5059 u93 93),(R (R (R Z7767 u47 47) u64 64) u94 94),Z1129⟩,⟨(R u57 Z2102 57),Z5868,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2906 u104 104),(R (R Z6842 u94 94) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u68 Z366 68),Z4153,(R Z7434 u94 94),(R u68 Z366 68)⟩,⟨(R u26 Z1290 26),(R Z5230 u93 93),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2276,Z6206,Z2276,Z2276⟩,⟨Z3076,(R Z6942 u110 110),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z680 78),(R Z4404 u93 93),(R (R Z7528 u47 47) u94 94),(R u78 Z680 78)⟩,⟨(R u96 Z1639 96),(R Z5565 u93 93),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6448 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u96 Z3300 96),Z7080,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u91 Z952 91),Z4638,(R (R Z7674 u104 104) u110 110),(R u91 Z952 91)⟩,⟨Z1871,Z5801,Z1871,Z1871⟩,⟨(R u117 Z2739 117),(R Z6666 u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3548,Z7190,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7227,(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z4668,Z7703,(R u68 Z1006 68)⟩,⟨Z1937,(R Z5823 u114 114),Z1937,Z1937⟩,⟨(R u53 Z2760 53),Z6734,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3823,(R Z7353 u94 94),(R u65 Z202 65)⟩,⟨Z1162,Z5130,(R (R Z7807 u64 64) u104 104),Z1162⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6026 u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2933 121),Z6876,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4200 u93 93),(R Z7460 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1381 91),Z5290,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2346 u110 110),Z6293,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3103,(R Z6996 u94 94),Z3103,Z3103⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4487,Z7567,(R (R u15 Z728 15) u47 47)⟩,⟨Z1712,(R Z5585 u93 93),Z1712,Z1712⟩,⟨Z2663,(R Z6524 u47 47),Z2663,Z2663⟩,⟨Z3353,(R Z7122 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3691,(R (R Z7253 u94 94) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),Z4694,(R Z7732 u64 64),(R u117 Z1053 117)⟩,⟨(R u103 Z2020 103),(R Z5840 u114 114),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2819 53),(R Z6789 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3862,(R Z7389 u47 47),(R u78 Z262 78)⟩,⟨Z1186,Z5169,(R (R Z7836 u64 64) u104 104),Z1186⟩,⟨Z2223,(R Z6092 u47 47),Z2223,Z2223⟩,⟨(R u57 Z2951 57),(R Z6907 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4240,(R Z7480 u47 47),(R u4 Z557 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5307,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u103 Z2441 103),Z6342,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3182 u64 64),(R (R Z7023 u104 104) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4510,(R Z7621 u104 104),(R u65 Z840 65)⟩,⟨(R Z1791 u39 39),Z5688,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2691,(R (R Z6560 u47 47) u94 94),Z2691,Z2691⟩,⟨Z3418,(R Z7149 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3733,(R (R Z7279 u104 104) u110 110),(R u4 Z144 4)⟩,⟨Z1105,Z4719,(R (R (R Z7755 u94 94) u104 104) u110 110),Z1105⟩,⟨Z2050,(R Z5856 u114 114),Z2050,Z2050⟩,⟨Z2878,Z6821,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z335 4),Z3885,Z7421,(R u4 Z335 4)⟩,⟨(R u96 Z1222 96),Z5186,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2259,(R Z6158 u47 47),Z2259,Z2259⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6926 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z595,(R Z4389 u93 93),Z7510,Z595⟩,⟨Z1553,(R Z5552 u93 93),Z1553,Z1553⟩,⟨Z2499,(R Z6398 u64 64),Z2499,Z2499⟩,⟨Z3247,Z7048,Z3247,Z3247⟩⟩,⟨⟨Z917,Z4614,(R (R Z7649 u47 47) u94 94),Z917⟩,⟨(R u4 Z1833 4),Z5704,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),(R Z6630 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3500,(R Z7178 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3778,(R Z7301 u104 104),(R u68 Z164 68)⟩,⟨Z1134,Z5068,(R Z7782 u104 104),Z1134⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5872,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2910 u104 104),(R Z6846 u94 94),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R Z384 u104 104),(R Z4166 u114 114),(R Z7441 u47 47),(R Z384 u104 104)⟩,⟨(R u26 Z1302 26),(R Z5234 u93 93),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u106 Z2281 106),(R Z6222 u47 47),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3086,(R Z6949 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4412 u93 93),(R Z7536 u47 47),(R (R u78 Z700 78) u110 110)⟩,⟨(R u96 Z1649 96),(R Z5569 u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2581,(R Z6456 u94 94),Z2581,Z2581⟩,⟨(R u96 Z3306 96),Z7086,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u91 Z961 91),Z4642,(R Z7678 u110 110),(R u91 Z961 91)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5807,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2743 117),(R Z6677 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3568,Z7194,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z7235 u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R Z4674 u114 114),(R Z7711 u64 64),(R u68 Z1013 68)⟩,⟨Z1948,(R Z5827 u114 114),Z1948,Z1948⟩,⟨(R u117 Z2781 117),Z6750,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3829,(R Z7360 u94 94),(R u65 Z212 65)⟩,⟨Z1166,Z5135,(R (R Z7816 u47 47) u64 64),Z1166⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R (R Z6880 u64 64) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,Z4220,(R Z7465 u47 47),Z493⟩,⟨(R u91 Z1387 91),Z5295,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,Z6301,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7000 u64 64) u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4492 u114 114),Z7586,(R u15 Z765 15)⟩,⟨(R Z1738 u42 42),(R Z5674 u114 114),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2668,(R Z6537 u94 94),Z2668,Z2668⟩,⟨Z3372,(R Z7127 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3706,(R Z7259 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),Z4699,(R Z7736 u94 94),(R u117 Z1065 117)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5844,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6798,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3873,(R Z7395 u47 47),(R u78 Z269 78)⟩,⟨(R Z1203 u32 32),Z5174,(R (R (R Z7841 u47 47) u64 64) u104 104),(R Z1203 u32 32)⟩,⟨Z2233,Z6102,Z2233,Z2233⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6911 u104 104),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4246,(R Z7484 u110 110),(R u4 Z564 4)⟩,⟨(R u96 Z1439 96),Z5311,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2465,Z6354,Z2465,Z2465⟩,⟨(R (R Z3207 u94 94) u110 110),Z7029,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩,⟨⟨(R u65 Z851 65),Z4594,(R Z7628 u110 110),(R u65 Z851 65)⟩,⟨Z1799,Z5692,Z1799,Z1799⟩,⟨Z2699,(R (R Z6566 u64 64) u94 94),Z2699,Z2699⟩,⟨Z3425,Z7156,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3739,Z7285,(R u4 Z152 4)⟩,⟨Z1118,Z4723,(R (R Z7759 u94 94) u110 110),Z1118⟩,⟨(R Z2054 u39 39),(R Z5860 u114 114),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2884 u64 64),(R Z6826 u47 47),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),Z3938,Z7425,(R u4 Z345 4)⟩,⟨(R u96 Z1228 96),Z5190,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2265 u42 42),Z6170,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 Z3039 121),(R Z6931 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4393 u93 93),(R Z7518 u110 110),(R u15 Z613 15)⟩,⟨(R u15 Z1573 15),(R Z5557 u93 93),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6409 u94 94),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3261,(R Z7065 u47 47),Z3261,Z3261⟩⟩,⟨⟨Z940,Z4622,(R Z7656 u110 110),Z940⟩,⟨(R u4 Z1838 4),(R Z5790 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),(R Z6644 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3527,(R Z7182 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3784,(R Z7306 u64 64),(R u68 Z168 68)⟩,⟨Z1141,Z5072,(R (R Z7786 u64 64) u104 104),Z1141⟩,⟨(R u121 Z2125 121),Z5970,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2917 57),(R Z6855 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4172,(R Z7446 u94 94),(R u1 Z398 1)⟩,⟨(R u26 Z1313 26),(R Z5252 u114 114),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2293,Z6234,Z2293,Z2293⟩,⟨Z3091,(R Z6972 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z4416 u93 93),(R Z7542 u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5573 u93 93) u114 114),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2623,(R Z6478 u110 110),Z2623,Z2623⟩,⟨(R u96 Z3310 96),(R Z7092 u47 47),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R u4 Z976 4),Z4646,(R Z7683 u110 110),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5811,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2748 117),(R Z6688 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3586,(R Z7198 u110 110),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R Z7205 u94 94),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),Z4654,(R (R Z7691 u94 94) u104 104),(R u4 Z986 4)⟩,⟨Z1924,Z5816,Z1924,Z1924⟩,⟨Z2753,(R (R Z6700 u64 64) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z173 68),Z3799,(R Z7333 u94 94),(R u68 Z173 68)⟩,⟨Z1154,(R (R Z5109 u93 93) u114 114),(R (R Z7791 u47 47) u110 110),Z1154⟩,⟨(R u106 Z2171 106),(R Z5990 u94 94),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2926 57),(R Z6865 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4179,(R Z7451 u94 94),(R u65 Z424 65)⟩,⟨(R u91 Z1373 91),Z5282,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2320,Z6262,Z2320,Z2320⟩,⟨Z3096,(R Z6981 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z711 15),Z4477,(R (R Z7553 u104 104) u110 110),(R u15 Z711 15)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z5578 u93 93),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2646,(R Z6493 u94 94),Z2646,Z2646⟩,⟨Z3323,(R Z7108 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,Z7246,(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R Z4682 u114 114),(R (R Z7722 u64 64) u104 104),(R u53 Z1027 53)⟩,⟨(R Z1973 u104 104),Z5833,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2789 117),(R Z6776 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z225,Z3837,(R Z7367 u47 47),Z225⟩,⟨Z1176,Z5162,(R Z7826 u64 64),Z1176⟩,⟨(R Z2214 u47 47),(R Z6061 u94 94),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2943 121),(R Z6895 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4227,Z7472,(R u91 Z535 91)⟩,⟨(R u91 Z1392 91),(R Z5300 u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2428,Z6318,Z2428,Z2428⟩,⟨Z3158,Z7007,Z3158,Z3158⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4500,(R (R Z7596 u64 64) u94 94),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1765,Z5680,Z1765,Z1765⟩,⟨Z2679,(R (R Z6546 u94 94) u104 104),Z2679,Z2679⟩,⟨Z3380,(R (R Z7134 u47 47) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3722,(R Z7264 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z4708,(R (R Z7742 u94 94) u104 104),Z1088⟩,⟨(R u103 Z2029 103),Z5849,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6803 u47 47),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z295 15),Z3878,(R Z7401 u94 94),(R u15 Z295 15)⟩,⟨(R u96 Z1210 96),(R Z5179 u114 114),(R Z7846 u47 47),(R u96 Z1210 96)⟩,⟨Z2239,Z6126,Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R Z6916 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4252,(R Z7491 u94 94),(R u68 Z581 68)⟩,⟨Z1472,(R (R Z5526 u93 93) u114 114),Z1472,Z1472⟩,⟨(R (R Z2477 u47 47) u64 64),Z6370,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3233 u64 64),(R (R Z7035 u47 47) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u26 Z875 26),Z4604,(R Z7642 u64 64),(R u26 Z875 26)⟩,⟨Z1815,(R Z5697 u114 114),Z1815,Z1815⟩,⟨(R Z2713 u114 114),Z6602,(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3470,(R (R Z7167 u47 47) u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3758,(R Z7290 u47 47),(R u4 Z157 4)⟩,⟨(R Z1126 u94 94),Z4730,(R (R Z7764 u94 94) u110 110),(R Z1126 u94 94)⟩,⟨(R u57 Z2097 57),Z5865,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2898,Z6837,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z353 4),(R Z4134 u93 93),(R Z7431 u47 47),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5227 u93 93),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2271 106),(R Z6194 u94 94),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3073 u64 64),Z6939,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4401 u93 93),(R (R Z7525 u94 94) u104 104),(R u78 Z634 78)⟩,⟨(R u91 Z1597 91),(R Z5562 u93 93),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6434 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u96 Z3297 96),(R Z7076 u104 104),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z947,Z4632,(R Z7666 u64 64),Z947⟩,⟨(R u68 Z1860 68),Z5798,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),(R (R Z6658 u104 104) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3540,(R Z7187 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3603,Z7220,(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z4660,(R (R Z7696 u64 64) u94 94),(R u68 Z999 68)⟩,⟨Z1931,Z5820,Z1931,Z1931⟩,⟨(R u53 Z2757 53),(R Z6710 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3805,(R Z7343 u94 94),(R u1 Z180 1)⟩,⟨Z1158,(R Z5113 u93 93),(R (R Z7795 u47 47) u64 64),Z1158⟩,⟨(R u106 Z2182 106),(R Z6018 u47 47),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2930 121),(R Z6872 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4187,(R Z7457 u110 110),(R u65 Z431 65)⟩,⟨(R u91 Z1377 91),(R Z5286 u114 114),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2342 u110 110),(R Z6284 u47 47),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3100,(R Z6991 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z719 15),Z4482,(R Z7562 u110 110),(R u15 Z719 15)⟩,⟨(R u65 Z1698 65),(R Z5582 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,(R Z6510 u104 104),Z2660,Z2660⟩,⟨Z3341,Z7116,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R Z7250 u94 94),(R u65 Z34 65)⟩,⟨(R u53 Z1039 53),(R Z4688 u114 114),(R (R Z7729 u64 64) u110 110),(R u53 Z1039 53)⟩,⟨(R u103 Z2014 103),Z5837,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2808 53),Z6785,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3859,(R (R Z7385 u47 47) u104 104),(R Z253 u14 14)⟩,⟨Z1180,(R Z5166 u114 114),(R Z7832 u64 64),Z1180⟩,⟨Z2220,(R Z6078 u104 104),Z2220,Z2220⟩,⟨(R u57 Z2947 57),Z6902,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4236,(R (R Z7476 u47 47) u104 104),(R u4 Z551 4)⟩,⟨(R u26 Z1410 26),Z5304,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u103 Z2435 103),(R Z6334 u110 110),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3179 u64 64),Z7020,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4504,(R Z7615 u47 47),(R u96 Z804 96)⟩,⟨(R Z1788 u39 39),Z5685,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2684,(R (R Z6554 u94 94) u110 110),Z2684,Z2684⟩,⟨Z3413,(R Z7142 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3729,(R Z7272 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,Z4716,(R Z7752 u94 94),Z1100⟩,⟨Z2045,(R Z5853 u114 114),Z2045,Z2045⟩,⟨Z2866,Z6816,Z2866,Z2866⟩⟩,⟨⟨(R u103 Z323 103),Z3882,Z7409,(R u103 Z323 103)⟩,⟨(R u96 Z1217 96),Z5183,(R (R Z7852 u47 47) u64 64),(R u96 Z1217 96)⟩,⟨Z2247,Z6142,Z2247,Z2247⟩,⟨(R u121 Z3026 121),Z6923,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4386 u93 93),Z7503,(R u68 Z589 68)⟩,⟨Z1509,(R Z5530 u93 93),Z1509,Z1509⟩,⟨Z2486,(R Z6386 u110 110),Z2486,Z2486⟩,⟨Z3243,(R Z7043 u94 94),Z3243,Z3243⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4610,(R (R Z7646 u94 94) u104 104),(R (R Z914 u90 90) u114 114)⟩,⟨(R u4 Z1827 4),Z5701,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2717,Z6622,Z2717,Z2717⟩,⟨Z3475,(R Z7172 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3763,Z7298,(R u68 Z161 68)⟩,⟨Z1130,Z5065,(R (R Z7768 u64 64) u94 94),Z1130⟩,⟨(R Z2105 u42 42),Z5869,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2907,(R Z6843 u94 94),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z371 68),Z4154,Z7435,(R u68 Z371 68)⟩,⟨(R u26 Z1294 26),(R Z5231 u93 93),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2278,(R Z6210 u104 104),Z2278,Z2278⟩,⟨Z3083,(R Z6943 u47 47),Z3083,Z3083⟩⟩,⟨⟨(R u78 Z683 78),(R Z4406 u93 93),(R Z7529 u94 94),(R u78 Z683 78)⟩,⟨(R u96 Z1640 96),(R (R Z5566 u93 93) u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6450,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u96 Z3303 96),(R Z7081 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u91 Z954 91),Z4639,(R (R Z7675 u47 47) u104 104),(R u91 Z954 91)⟩,⟨(R u53 Z1877 53),(R Z5804 u114 114),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2740 117),(R (R Z6670 u64 64) u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3550,Z7191,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7228 u94 94),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z4670,(R Z7704 u64 64),(R u68 Z1008 68)⟩,⟨Z1939,(R Z5824 u114 114),Z1939,Z1939⟩,⟨(R u53 Z2761 53),Z6736,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3826,(R (R Z7356 u94 94) u104 104),(R u65 Z206 65)⟩,⟨Z1163,Z5131,(R Z7811 u64 64),Z1163⟩,⟨(R u106 Z2186 106),(R Z6028 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2934 121),(R Z6877 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4206,Z7461,(R u106 Z470 106)⟩,⟨(R u91 Z1384 91),Z5291,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2347,Z6294,Z2347,Z2347⟩,⟨Z3104,(R (R Z6997 u94 94) u110 110),Z3104,Z3104⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4488,(R Z7568 u94 94),(R (R u15 Z729 15) u47 47)⟩,⟨Z1724,(R Z5586 u93 93),Z1724,Z1724⟩,⟨Z2665,Z6526,Z2665,Z2665⟩,⟨Z3355,(R Z7124 u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3692,(R (R Z7254 u47 47) u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z4695,(R Z7733 u94 94),(R u117 Z1056 117)⟩,⟨(R u103 Z2021 103),(R Z5841 u114 114),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2821 53),Z6791,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3863,(R Z7391 u64 64),(R u78 Z263 78)⟩,⟨Z1189,Z5170,(R (R (R Z7837 u47 47) u104 104) u110 110),Z1189⟩,⟨Z2224,Z6094,Z2224,Z2224⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6908,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4242,Z7481,(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5308,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u103 Z2444 103),(R Z6346 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3183,(R Z7025 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z843 65),Z4512,(R (R Z7622 u64 64) u104 104),(R u65 Z843 65)⟩,⟨(R u103 Z1792 103),Z5689,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2692,(R Z6561 u94 94),Z2692,Z2692⟩,⟨Z3420,Z7150,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3735,(R (R Z7280 u47 47) u104 104),(R u4 Z145 4)⟩,⟨Z1108,Z4720,(R (R (R Z7756 u47 47) u94 94) u104 104),Z1108⟩,⟨(R Z2051 u39 39),(R Z5857 u114 114),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2880 u64 64),(R Z6823 u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,(R Z7422 u64 64),(R u4 Z339 4)⟩,⟨(R u96 Z1223 96),Z5187,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2261,Z6162,Z2261,Z2261⟩,⟨(R u121 Z3036 121),(R Z6928 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z599,(R Z4390 u93 93),(R Z7511 u64 64),Z599⟩,⟨(R u15 Z1567 15),(R Z5554 u93 93),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6400 u64 64),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3258,(R Z7050 u47 47),Z3258,Z3258⟩⟩,⟨⟨Z924,Z4616,(R Z7650 u94 94),Z924⟩,⟨(R u4 Z1834 4),Z5705,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z6634,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3503,Z7179,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3780,Z7302,(R u68 Z165 68)⟩,⟨Z1135,Z5069,(R (R Z7783 u104 104) u110 110),Z1135⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5914 u94 94),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2911 u104 104),(R (R Z6847 u64 64) u94 94),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z387,(R Z4168 u114 114),Z7442,Z387⟩,⟨(R u26 Z1305 26),Z5249,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u106 Z2282 106),(R Z6224 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3088,(R Z6958 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z4413 u93 93),Z7537,(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u96 Z1650 96),(R Z5570 u93 93),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2582,Z6462,Z2582,Z2582⟩,⟨Z3307,Z7087,Z3307,Z3307⟩⟩,⟨⟨Z966,Z4643,Z7680,Z966⟩,⟨(R u117 Z1903 117),Z5808,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),(R Z6680 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3582,Z7195,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7237 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z4676 u114 114),(R Z7715 u47 47),(R u68 Z1015 68)⟩,⟨Z1957,Z5828,Z1957,Z1957⟩,⟨(R u117 Z2782 117),Z6756,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3830,(R (R Z7361 u64 64) u94 94),(R u65 Z213 65)⟩,⟨Z1167,Z5136,(R Z7817 u64 64),Z1167⟩,⟨Z2191,Z6041,Z2191,Z2191⟩,⟨(R u121 Z2938 121),(R (R Z6882 u47 47) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4222,Z7466,(R u15 Z500 15)⟩,⟨(R u91 Z1388 91),Z5296,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2362,Z6302,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7003 u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z767 15),Z4494,(R Z7587 u64 64),(R u15 Z767 15)⟩,⟨(R u106 Z1740 106),Z5676,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2669,(R Z6538 u94 94),Z2669,Z2669⟩,⟨Z3373,(R Z7128 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3716,Z7260,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1070 u93 93),Z4700,(R (R Z7737 u94 94) u110 110),(R Z1070 u93 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5845,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u117 Z2836 117),Z6799,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3874,(R (R Z7396 u47 47) u64 64),(R u78 Z274 78)⟩,⟨Z1205,Z5175,(R (R Z7842 u64 64) u104 104),Z1205⟩,⟨Z2234,Z6106,Z2234,Z2234⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6912,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4248,(R (R Z7485 u64 64) u110 110),(R u4 Z566 4)⟩,⟨Z1450,Z5312,Z1450,Z1450⟩,⟨Z2467,Z6358,Z2467,Z2467⟩,⟨(R (R Z3208 u94 94) u110 110),(R Z7030 u64 64),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩,⟨⟨(R u65 Z854 65),Z4596,(R (R Z7631 u47 47) u64 64),(R u65 Z854 65)⟩,⟨(R u103 Z1802 103),(R Z5693 u114 114),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2700,(R (R Z6568 u64 64) u94 94),Z2700,Z2700⟩,⟨Z3427,(R Z7157 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3741,(R Z7286 u64 64),(R u4 Z153 4)⟩,⟨Z1121,Z4724,(R (R Z7760 u47 47) u94 94),Z1121⟩,⟨(R Z2055 u39 39),(R Z5861 u114 114),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2885 u64 64),(R Z6828 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z3970,Z7426,(R u4 Z346 4)⟩,⟨Z1231,Z5191,Z1231,Z1231⟩,⟨(R Z2266 u42 42),Z6174,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6934,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4395 u93 93),Z7520,(R u15 Z614 15)⟩,⟨(R (R Z1575 u27 27) u32 32),(R Z5558 u93 93),(R (R Z1575 u27 27) u32 32),(R (R Z1575 u27 27) u32 32)⟩,⟨(R Z2505 u104 104),(R Z6410 u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3263,Z7068,Z3263,Z3263⟩⟩,⟨⟨(R Z941 u27 27),Z4624,(R Z7657 u47 47),(R Z941 u27 27)⟩,⟨(R u68 Z1848 68),Z5792,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z6646,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3530,Z7183,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3786,(R Z7317 u47 47),(R u68 Z169 68)⟩,⟨Z1146,(R Z5103 u93 93),(R Z7787 u110 110),Z1146⟩,⟨(R u121 Z2126 121),Z5974,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2918 57),(R Z6857 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4174,(R (R Z7447 u94 94) u104 104),(R u65 Z415 65)⟩,⟨(R u91 Z1368 91),Z5256,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨Z3092,Z6973,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z706 15),(R Z4417 u93 93),(R Z7543 u47 47),(R u15 Z706 15)⟩,⟨(R u96 (R Z1654 u94 94) 96),(R (R Z5574 u93 93) u114 114),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2634,(R Z6484 u47 47),Z2634,Z2634⟩,⟨Z3311,Z7093,Z3311,Z3311⟩⟩,⟨⟨(R u4 Z978 4),Z4647,(R (R Z7684 u64 64) u110 110),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5812,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2749 117),(R (R Z6690 u47 47) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3589,(R Z7199 u47 47),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38851 ok38851)
