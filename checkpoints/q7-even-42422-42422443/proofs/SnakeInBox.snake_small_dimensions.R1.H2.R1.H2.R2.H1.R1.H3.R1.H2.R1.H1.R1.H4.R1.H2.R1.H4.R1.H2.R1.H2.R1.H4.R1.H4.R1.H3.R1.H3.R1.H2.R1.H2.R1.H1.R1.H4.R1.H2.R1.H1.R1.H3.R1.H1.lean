import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s31514 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 1080958476085788716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750395977) (lf 1022405085738827788) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 7674674278363839266836) (lf 1974385) (lf 1974385))) (node (node (lf 7379454317793767374980) (lf 11543830572) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 8486511179185817124916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798001593970114710) (lf 1022418281220735008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023655) (lf 936852087324147744) (lf 2023655) (lf 2023655))) (node (node (lf 12147925139) (lf 102263507550266) (lf 12147925139) (lf 12147925139)) (node (lf 3825639449) (lf 139654083887216) (lf 3825639449) (lf 3825639449)) (node (lf 53332689952801) (lf 1022425980218163268) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002353) (lf 1153029268558086192) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14832607381) (lf 1080983766396960858) (lf 14832607381) (lf 14832607381)) (node (lf 109964384813188) (lf 1026938369496236116) (lf 109964384813188) (lf 109964384813188)) (node (lf 1108012517094375590) (lf 8560172032700990390284) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3309861) (lf 1153035867104346182) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138823) (lf 3391845) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 9371954890327439704108) (lf 3825541157) (lf 3825541157)) (node (lf 1080987069898621072) (lf 124806381305870) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1153054011597586640) (lf 140752253517844) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 9887797121270329483268) (lf 98965106884660) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703057) (lf 125356808634426) (lf 7583703057) (lf 7583703057)) (node (lf 1008925627905540248) (lf 1022424878559035428) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443449529) (lf 1153049058693939232) (lf 16443449529) (lf 16443449529))) (node (node (lf 5972893717) (lf 1144016568994218042) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029082) (lf 1144016568389894202) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474257) (lf 1022439175163199568) (lf 141302345474257) (lf 141302345474257)) (node (lf 3416479) (lf 1153025970560024632) (lf 3416479) (lf 3416479))) (node (node (lf 14966841499) (lf 1080989263820882020) (lf 14966841499) (lf 14966841499)) (node (lf 1646665) (lf 1144046255204073556) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 120956614033422) (lf 16175145189) (lf 16175145189)) (node (lf 3178809) (lf 1153049062854688862) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 7896044232040197341236) (lf 1400875) (lf 1400875)) (node (lf 102762974708232082422267924) (lf 124807187431444) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056437) (lf 140750106050582) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 1144013269854748677) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 15033172052) (lf 12148170915) (lf 12148170915)) (node (lf 9224362949183415074970) (lf 1044959919260631078) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072827) (lf 1153025969217847332) (lf 2072827) (lf 2072827))) (node (node (lf 50031738707979) (lf 138547391594572) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564859) (lf 8855464078357723643962) (lf 1564859) (lf 1564859)) (node (lf 811043) (lf 720652908340822028) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 972891881338503248) (lf 3162383) (lf 3162383))) (node (node (lf 15100813457) (lf 810742496027377708) (lf 15100813457) (lf 15100813457)) (node (lf 14564270277) (lf 9372026971011221946454) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 122058407919630) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490115))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 11068532859376786292772) (lf 1080962874132299828) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311441748119) (lf 1022439171270885398) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 1153029267081691162) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403094675) (lf 15436128358) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995733) (lf 131956025983066) (lf 103915996995733) (lf 103915996995733)) (node (lf 17114603743) (lf 1022431476971077688) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345000124) (lf 999920074696146982) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12684894363) (lf 138547391594580) (lf 12684894363) (lf 12684894363)) (node (lf 13356277955) (lf 1035947767908483148) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 7674566187574735667212) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326231) (lf 990910678028714046) (lf 3326231) (lf 3326231))) (node (node (lf 55528894308389) (lf 7896044227642150830124) (lf 55528894308389) (lf 55528894308389)) (node (lf 59928820162629) (lf 8855464099248444571744) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501029) (lf 140753058463758) (lf 8389501029) (lf 8389501029)) (lf 3211601)))) (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 10847144904496058220550) (lf 8265105209906579554348) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62127843418129) (lf 124807187365900) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992432) (lf 972880883537870868) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5033271307) (lf 981879285827190828) (lf 5033271307) (lf 5033271307)) (node (lf 12819243175) (lf 8855464075059188760628) (lf 12819243175) (lf 12819243175)) (node (lf 53332287348761) (lf 1022431475360464928) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 1153025968949411872) (lf 16577781975) (lf 16577781975))) (node (node (lf 1252013892092182534) (lf 1008908577555300357) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 101716906541208) (lf 981886979388571706) (lf 101716906541208) (lf 101716906541208)) (node (lf 1585320401457250336) (lf 1022439174357893188) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 141304358904033) (lf 1153035865627951152) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 990895282853200020) (lf 1026943869269082208) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 125357748953220) (lf 1080983764853276756) (lf 125357748953220) (lf 125357748953220)) (node (lf 57731273498665) (lf 1153040261258608652) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309863) (lf 990910679236673616) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 9372026947921477763116) (lf 7046897705) (lf 7046897705)) (node (lf 6107619411) (lf 124808529051662) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011328954544) (lf 6789122477532624715798) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1215980696489771014) (lf 1008905279020367879) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 16174686381) (lf 139650460008506) (lf 16174686381) (lf 16174686381)) (node (lf 12765696389844702937114) (lf 124809335046180) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 15638143161) (lf 7231916400593078714404) (lf 15638143161) (lf 15638143161))) (node (node (lf 10268893333) (lf 117656804573260) (lf 10268893333) (lf 10268893333)) (node (lf 103916399665325) (lf 8855401027962940342330) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709622460577) (lf 124809335472216) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 8191291218610912624696) (lf 3178761) (lf 3178761))) (node (node (lf 999903581619568790) (lf 1144039658604183652) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 7047028807) (lf 8855419057754612645974) (lf 7047028807) (lf 7047028807)) (node (lf 16175145129) (lf 1044923081459761166) (lf 16175145129) (lf 16175145129)) (lf 3391803))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 1417387) (lf 9297996781644673400884) (lf 1417387) (lf 1417387)) (node (lf 52232775721043) (lf 124809334915092) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056439) (lf 1153035863883120662) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 12482723847) (lf 14026940557) (lf 14026940557)) (node (lf 837768498751226002) (lf 16912449620) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16980386013) (lf 124807187660848) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1153035864822644772) (lf 2072701) (lf 2072701))) (node (node (lf 1269899) (lf 117656804573268) (lf 1269899) (lf 1269899)) (node (lf 4228325425) (lf 9372080998813587701818) (lf 4228325425) (lf 4228325425)) (node (lf 1859747) (lf 5903624713299868942348) (lf 1859747) (lf 1859747)) (node (lf 3293455) (lf 120960776110168) (lf 3293455) (lf 3293455))) (node (node (lf 2885984291) (lf 102266124582956) (lf 2885984291) (lf 2885984291)) (node (lf 15638143177) (lf 8855446081551400173658) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 120959432949774) (lf 1941675) (lf 1941675)) (lf 3162439))) (node (node (node (lf 1384583) (lf 3539325) (lf 1384583) (lf 1384583)) (node (lf 103915728511147) (lf 8265105214304626065460) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311441649815) (lf 1022413882771505178) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 1153040262198132762) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013723795) (lf 16107233392) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 126458870415456) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699612375) (lf 140752723574840) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902529118) (lf 8560118009296671146032) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14832328853) (lf 981902375571374166) (lf 14832328853) (lf 14832328853)) (node (lf 14161633475) (lf 1026943867054456908) (lf 14161633475) (lf 14161633475)) (node (lf 65427989127207) (lf 7231916387398939181068) (lf 65427989127207) (lf 65427989127207)) (node (lf 3277083) (lf 1153043563148984382) (lf 3277083) (lf 3277083))) (node (node (lf 88255274414891845003001860) (lf 9297996777246626889772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531386380) (lf 9298194964217533874272) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389500973) (lf 1153003977911222292) (lf 8389500973) (lf 8389500973)) (lf 3375445)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 8265123224305089069100) (lf 15503515811) (lf 15503515811)) (node (lf 12396716473473078722576) (lf 124809334849548) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057856689) (lf 990896381558767636) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476770955) (lf 1135001673158066220) (lf 11476770955) (lf 11476770955)) (node (lf 12752126122) (lf 9371981916323250487348) (lf 12752126122) (lf 12752126122)) (node (lf 12691792317210438467608) (lf 1044959918857977888) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577798361) (lf 990906277968871456) (lf 16577798361) (lf 16577798361))) (node (node (lf 963853893275631750) (lf 1035930177937129530) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104751532957909018) (lf 1135009369000869946) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490653) (lf 1022435875957178438) (lf 141302345490653) (lf 141302345490653)) (node (lf 17248952545) (lf 140752253747248) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805797015) (lf 1080987063388209157) (lf 10805797015) (lf 10805797015)) (node (lf 12027736550504451858438) (lf 1080987063388209236) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13282160193960348811304) (lf 8560289126291302236172) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3457325) (lf 1153043564356943952) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 123157382692916) (lf 15637749927) (lf 15637749927)) (node (lf 14430134467) (lf 127558583386126) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 846773497035620374) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1026919680147488820) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 15033172044) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610379350171) (lf 1022413883576811558) (lf 122610379350171) (lf 122610379350171)) (node (lf 1108019664322756792) (lf 1153018272636338212) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12416393365) (lf 123154228576332) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 8412697184591615311930) (lf 16980091067) (lf 16980091067)) (node (lf 8302034753247350751392) (lf 140754334449752) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293449) (lf 8560289150480558047288) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 1135033558995271782) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 8855446079352376918102) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 936845484885409806) (lf 892971) (lf 892971)) (lf 3522875))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (node (lf 1400995) (lf 1026919677798481972) (lf 1400995) (lf 1400995)) (node (lf 48934106488855) (lf 1022405086409916438) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 1153049058022850582) (lf 2056419) (lf 2056419))) (node (node (lf 936845490254913676) (lf 1089620) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 31339638464533) (lf 125358687682646) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825498701915) (lf 1022435874480783408) (lf 69825498701915) (lf 69825498701915)) (node (lf 208915598884972) (lf 6789194543922755797030) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12550627467) (lf 125351037140999) (lf 12550627467) (lf 12550627467)) (node (lf 175926021652528) (lf 126450682986572) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076773038304280644) (lf 990873291277369356) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227925) (lf 122060556173406) (lf 3227925) (lf 3227925))) (node (node (lf 11476967587) (lf 119858310889516) (lf 11476967587) (lf 11476967587)) (node (lf 6107521091) (lf 8855464095949909688410) (lf 6107521091) (lf 6107521091)) (node (lf 2056363) (lf 140751447654414) (lf 2056363) (lf 2056363)) (lf 3342663))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 97318390243469) (lf 9371909858729212428340) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 1022431474957811738) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 990882088712699936) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 17046683653) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 126459138850916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 17114587355) (lf 124808529936464) (lf 17114587355) (lf 17114587355)) (node (lf 115457101795695841518534718) (lf 972880885416919088) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805747853) (lf 1080981567373705302) (lf 10805747853) (lf 10805747853)) (node (lf 55531042021443) (lf 1144037459110920268) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798886) (lf 8191183108030599725068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 1153030369411907652) (lf 3277089) (lf 3277089))) (node (node (lf 125906229436579) (lf 1008900880974053420) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966989003) (lf 9372081019704308629600) (lf 14966989003) (lf 14966989003)) (node (lf 16175177901) (lf 7674566191972782178324) (lf 16175177901) (lf 16175177901)) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 9371927868729675431980) (lf 3288670247) (lf 3288670247)) (node (lf 15101206673) (lf 124804502028302) (lf 15101206673) (lf 15101206673)) (node (lf 141303419314385) (lf 1153030366190682132) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1155085) (lf 12080685108) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 12482936890) (lf 3288703017) (lf 3288703017)) (node (lf 14564384969) (lf 1022413883442593828) (lf 14564384969) (lf 14564384969)) (node (lf 17248985305) (lf 999920074293493792) (lf 17248985305) (lf 17248985305))) (node (node (lf 3825410071) (lf 1135009369000722439) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 1008908577555513402) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490641) (lf 140752723689542) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195139) (lf 936852088934760504) (lf 3195139) (lf 3195139))) (node (node (lf 14966595735) (lf 1135030260460388448) (lf 14966595735) (lf 14966595735)) (node (lf 14430036163) (lf 1144039658134208596) (lf 14430036163) (lf 14430036163)) (node (lf 16175145191) (lf 140747420631054) (lf 16175145191) (lf 16175145191)) (node (lf 3375413) (lf 1153043564893814872) (lf 3375413) (lf 3375413)))) (node (node (node (lf 172037) (lf 3391851) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 138550545711156) (lf 12416589993) (lf 12416589993)) (node (lf 981902380672499858) (lf 1022407285298987028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811059) (lf 936852086653059094) (lf 811059) (lf 811059))) (node (node (lf 5435957263) (lf 1080962875541815348) (lf 5435957263) (lf 5435957263)) (node (lf 3557187619) (lf 16912449612) (lf 3557187619) (lf 3557187619)) (node (lf 122610245066907) (lf 1022425978204897318) (lf 122610245066907) (lf 122610245066907)) (node (lf 1024123) (lf 882808892064038948) (lf 1024123) (lf 1024123))) (node (node (lf 14564139161) (lf 126452763508812) (lf 14564139161) (lf 14564139161)) (node (lf 16980091053) (lf 8412724206189379584058) (lf 16980091053) (lf 16980091053)) (node (lf 9445746396616225063072) (lf 17181925596) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244301) (lf 120959433932868) (lf 3244301) (lf 3244301))) (node (node (lf 1319065) (lf 1144046255808168048) (lf 1319065) (lf 1319065)) (node (lf 14027399367) (lf 8855464093750886432854) (lf 14027399367) (lf 14027399367)) (node (lf 811083) (lf 140749836845070) (lf 811083) (lf 811083)) (lf 3473729))) (node (node (node (lf 204817) (lf 3187075) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 1144013269854945332) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151126) (lf 1022424877619511318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 1153018271965249562) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 14630821978) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447603) (lf 139652339056726) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101321435) (lf 140754334122032) (lf 15101321435) (lf 15101321435)) (node (lf 141304224653501) (lf 120958896881702) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111115) (lf 131948912214021) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 1008923970718318668) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 990874390789013516) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 140753059151976) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 131952938975276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663115) (lf 9371981937213971415130) (lf 1663115) (lf 1663115)) (node (lf 7584194661) (lf 127558113624078) (lf 7584194661) (lf 7584194661)) (lf 3457357))) (node (node (node (lf 1646737) (lf 1105925) (lf 1646737) (lf 1646737)) (node (lf 103915460010125) (lf 8855419039062914973748) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191327264458147414166) (lf 140752723329050) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 1153018272367902752) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182836929063844724740) (lf 102259682131973) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 131956831289446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2089183) (lf 17181728956) (lf 2089183) (lf 2089183)) (node (lf 1153061709118619838) (lf 140750106263600) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14832377997) (lf 1008926172358901850) (lf 14832377997) (lf 14832377997)) (node (lf 97926090784102505085681668) (lf 1080990361923141708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108013067185963206) (lf 140750105968652) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3178789) (lf 140752253911108) (lf 3178789) (lf 3178789))) (node (node (lf 125906229502117) (lf 963864884029325356) (lf 125906229502117) (lf 125906229502117)) (node (lf 14899871946) (lf 9372026978707803340900) (lf 14899871946) (lf 14899871946)) (node (lf 1135039063399366828) (lf 7231862348601457147924) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211609))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 8412526040113757855876) (lf 1135001672419541036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 62127843418185) (lf 1022407284762116108) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 990893083023835156) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1006739467) (lf 94566926090284) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 8855446060660679245876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777753) (lf 124807187529760) (lf 1777753) (lf 1777753)) (node (lf 2023639) (lf 120958896832544) (lf 2023639) (lf 2023639))) (node (node (lf 12147957909) (lf 102263641767994) (lf 12147957909) (lf 12147957909)) (node (lf 1405154423310975000) (lf 139654889193596) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332287299617) (lf 1022431477776384068) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304359002337) (lf 8560181059691454447664) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14832607373) (lf 1135026961791287386) (lf 14832607373) (lf 14832607373)) (node (lf 1026930679425286276) (lf 1080981565829988436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 1153030365653811212) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 999920076843630662) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 9371972904725949218860) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 15235252238) (lf 1728595) (lf 1728595)) (node (lf 1153054011597586608) (lf 8560289130689348747284) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 11610988683) (lf 963869285364187188) (lf 11610988683) (lf 11610988683)) (node (lf 11216124826914660876304) (lf 126456320278586) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 1022425978070679588) (lf 1794139) (lf 1794139)) (node (lf 17248887001) (lf 1153012775078117412) (lf 17248887001) (lf 17248887001))) (node (node (lf 3825475609) (lf 8926167116) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150619963546) (lf 8043744288718243676218) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890896033) (lf 1044959922079203408) (lf 123709890896033) (lf 123709890896033)) (node (lf 3514795) (lf 990899682509619256) (lf 3514795) (lf 3514795))) (node (node (lf 14966841495) (lf 1080989263955099748) (lf 14966841495) (lf 14966841495)) (node (lf 4899528773) (lf 1144052852273938516) (lf 4899528773) (lf 4899528773)) (node (lf 15638241481) (lf 140747823333390) (lf 15638241481) (lf 15638241481)) (lf 3277113))) (node (node (node (lf 1351813) (lf 3457393) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 8043618184630142189620) (lf 3959791659) (lf 3959791659)) (node (lf 12544308434414017740820) (lf 1022424877485293588) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007267) (lf 990896381692985366) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 1144013269854748679) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 15301640276) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956382669815962) (lf 140752723427366) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089211) (lf 990899681167441956) (lf 2089211) (lf 2089211))) (node (node (lf 1270046982567772170) (lf 138547525812300) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 17114325179) (lf 9298185936127558189114) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 936825693675831308) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 120960239239248) (lf 3211535) (lf 3211535))) (node (node (lf 15100813465) (lf 8043591158634331406380) (lf 15100813465) (lf 15100813465)) (node (lf 15638012101) (lf 9372081014206750490710) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 17181409294) (lf 1941731) (lf 1941731)) (lf 3227973))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068532859376786292748) (lf 1135006070466052148) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122610110881991) (lf 140752723296278) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566517) (lf 990906277566218266) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013707411) (lf 15435874311) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 138553095848026) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843423) (lf 1022435875017654328) (lf 1843423) (lf 1843423)) (node (lf 9445872513899808129212) (lf 140752253665318) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832378011) (lf 138547525812308) (lf 14832378011) (lf 14832378011)) (node (lf 13624713411) (lf 1080983764853276748) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 8560009903114404757516) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162395) (lf 1153040264614051902) (lf 3162395) (lf 3162395))) (node (node (lf 55528894341157) (lf 8043618180232095678508) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 9298185957018279116896) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 5903633724897170210836) (lf 7315693645) (lf 7315693645)) (lf 3244369)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 1324114368224616454) (lf 8855401020266358947884) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 62128917192721) (lf 1022424876948422668) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510795824) (lf 120958896734228) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812062219) (lf 1008900880973791237) (lf 1812062219) (lf 1812062219)) (node (lf 12819194023) (lf 9298185932829023305780) (lf 12819194023) (lf 12819194023)) (node (lf 53332287332425) (lf 1022435873407041568) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249001705) (lf 990899680899006496) (lf 17249001705) (lf 17249001705))) (node (node (lf 10256777027746147745798) (lf 1008908577555300359) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1531963) (lf 1008908577555447866) (lf 1531963) (lf 1531963)) (node (lf 1585320401054597152) (lf 1044959921273897028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17249050865) (lf 1153040263674527792) (lf 17249050865) (lf 17249050865))) (node (node (lf 990895282853200012) (lf 1026943867054456839) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1630279) (lf 1135026961187029076) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 999920072951316492) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326247) (lf 1153040265822011472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 9372080991117006307372) (lf 11342766245) (lf 11342766245)) (node (lf 6107586627) (lf 124809065988110) (lf 6107586627) (lf 6107586627)) (node (lf 974965) (lf 990879889018322966) (lf 974965) (lf 974965))) (node (node (lf 1215980696489771014) (lf 1008905281637974068) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 16174686377) (lf 688204) (lf 16174686377) (lf 16174686377)) (node (lf 12765696388194831515674) (lf 1044959919126413348) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153056760913527000) (lf 7969786163542802956324) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10805780631) (lf 119855693643852) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 9298122885732774887482) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441441) (lf 1022439175700070488) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211529) (lf 999920075904106552) (lf 3211529) (lf 3211529))) (node (node (lf 122058542678170) (lf 1144039658738401380) (lf 122058542678170) (lf 122058542678170)) (node (lf 5436416069) (lf 9298140915524447191126) (lf 5436416069) (lf 5436416069)) (node (lf 8855486620552901755048) (lf 140748226035726) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440955))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 98961684267060) (lf 11611234467) (lf 11611234467)) (node (lf 52232775721031) (lf 1044959918052671508) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 990910675344359446) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 12483354682) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 17046683732) (lf 1482805) (lf 1482805)) (node (lf 138553499295962) (lf 1022424879364341808) (lf 138553499295962) (lf 138553499295962)) (node (lf 1711436586065756268) (lf 999920074561929252) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1532059) (lf 119855693643860) (lf 1532059) (lf 1532059)) (node (lf 4228325409) (lf 119852807913548) (lf 4228325409) (lf 4228325409)) (node (lf 1876069) (lf 6789068428839538032652) (lf 1876069) (lf 1876069)) (node (lf 3326223) (lf 999917877149286488) (lf 3326223) (lf 3326223))) (node (node (lf 3422904355) (lf 11543347244) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 9298167939321234718810) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 140750642249742) (lf 1859787) (lf 1859787)) (lf 3227975))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 8412679166894570913844) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804250415255) (lf 1022418280818081818) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072821) (lf 1044956070164627482) (lf 2072821) (lf 2072821))) (node (node (lf 14161207443) (lf 16912449541) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 131956428636256) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070935) (lf 140754334187576) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544902529086) (lf 1153022671488221232) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684845197) (lf 1008923973335646294) (lf 12684845197) (lf 12684845197)) (node (lf 8338874188302428700867) (lf 1035951066443415628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 7674638245168773726220) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 1153049060707205182) (lf 3178785) (lf 3178785))) (node (node (lf 125905424130211) (lf 9371783753541599313964) (lf 125905424130211) (lf 125905424130211)) (node (lf 12249124496039062568972) (lf 9371981940512506298464) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315497005) (lf 846761402273316884) (lf 7315497005) (lf 7315497005)) (lf 3424597)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 1035920284480454790) (lf 8486484153190006341676) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15101206729) (lf 1044959917515800588) (lf 15101206729) (lf 15101206729)) (node (lf 141303419347153) (lf 1153025968144105492) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13624254603) (lf 1144008871808172037) (lf 13624254603) (lf 13624254603)) (node (lf 12752126118) (lf 9372026952319524274228) (lf 12752126118) (lf 12752126118)) (node (lf 12691792317210304249880) (lf 140752723378208) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577798329) (lf 1153035864554209312) (lf 16577798329) (lf 16577798329))) (node (node (lf 1253401) (lf 1080966174210916410) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957843482) (lf 1144016568389828666) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025212065) (lf 124809335324742) (lf 123710025212065) (lf 123710025212065)) (node (lf 1157564759124345056) (lf 1153043562209460272) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 12819112091) (lf 1080987063388209159) (lf 12819112091) (lf 12819112091)) (node (lf 14430052551) (lf 1144037459110920276) (lf 14430052551) (lf 14430052551)) (node (lf 13282160193960214593576) (lf 1153043559793541132) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522861) (lf 1153049061915164752) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 125356405981236) (lf 11879653541) (lf 11879653541)) (node (lf 14430134419) (lf 17181728782) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 990888685111476246) (lf 974931) (lf 974931))) (node (node (lf 1140973581) (lf 1035926877187244039) (lf 1140973581) (lf 1140973581)) (node (lf 1080961228892078224) (lf 15301640268) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 121510733439179) (lf 1022418281623388198) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153056760108089528) (lf 990893084097576996) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14563877013) (lf 123151745384455) (lf 14563877013) (lf 14563877013)) (node (lf 12685058221) (lf 8855419042361449857082) (lf 12685058221) (lf 12685058221)) (node (lf 9445746397716005191840) (lf 124809469722718) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326217) (lf 1153043562746331192) (lf 3326217) (lf 3326217))) (node (node (lf 6509830169) (lf 1144040758250029158) (lf 6509830169) (lf 6509830169)) (node (lf 7047094345) (lf 9298167937122211463254) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 120958090608654) (lf 909411) (lf 909411)) (lf 3350935))) (node (node (node (lf 1630343) (lf 3539315) (lf 1630343) (lf 1630343)) (node (lf 1532075) (lf 1035926877187440692) (lf 1532075) (lf 1532075)) (node (lf 65427317907527) (lf 1022407285433204758) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056403) (lf 6493974574551758274586) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1106004) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741530148) (lf 126458199326806) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 69825498701911) (lf 124809335144496) (lf 69825498701911) (lf 69825498701911)) (node (lf 1711436586065756268) (lf 8560081975002093977638) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14698373275) (lf 125353386082388) (lf 14698373275) (lf 14698373275)) (node (lf 175926021652512) (lf 131948912214092) (lf 175926021652512) (lf 175926021652512)) (node (lf 107598678076773038304280612) (lf 8191020978444014092300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277077) (lf 17181671612) (lf 3277077) (lf 3277077))) (node (node (lf 12013838499) (lf 123156845821996) (lf 12013838499) (lf 12013838499)) (node (lf 6107521035) (lf 9298185953719744233562) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 120960775290894) (lf 1663147) (lf 1663147)) (lf 3375437))) (node (node (node (lf 1646725) (lf 3473791) (lf 1646725) (lf 1646725)) (node (lf 130304007577765) (lf 8265123228703135580212) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804653068439) (lf 1022435873004388378) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549813) (lf 1153011675298037792) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 17046741118) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 131956697071716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 17114587351) (lf 124809066807384) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953151) (lf 120958896963632) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12684894357) (lf 1135024762163740679) (lf 12684894357) (lf 12684894357)) (node (lf 46734412161093) (lf 1035953265466703948) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563297027211302) (lf 882808890453426188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326241) (lf 8560226106682844512324) (lf 3326241) (lf 3326241))) (node (node (lf 99517413531813) (lf 1035922479140929580) (lf 99517413531813) (lf 99517413531813)) (node (lf 14966988999) (lf 9298194966416557129828) (lf 14966988999) (lf 14966988999)) (node (lf 16980484325) (lf 990879888884105236) (lf 16980484325) (lf 16980484325)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 8486511174787770613804) (lf 3825541159) (lf 3825541159)) (node (lf 16174948497) (lf 124805307432974) (lf 16174948497) (lf 16174948497)) (node (lf 141303419314353) (lf 990906277163565076) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 42334217707533) (lf 98961147199495) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695672361) (lf 117660227125306) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384921) (lf 1022418281489170468) (lf 14564384921) (lf 14564384921)) (node (lf 17248985273) (lf 1044956070567280672) (lf 17248985273) (lf 17248985273))) (node (node (lf 5972893719) (lf 1135009369739460666) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648939) (lf 1026922976333430842) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890961617) (lf 140754334302278) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227907) (lf 140750106329144) (lf 3227907) (lf 3227907))) (node (node (lf 14966841505) (lf 1144037459110920197) (lf 14966841505) (lf 14966841505)) (node (lf 15503777987) (lf 1080990361923141716) (lf 15503777987) (lf 15503777987)) (node (lf 132506789404873) (lf 747680004065902606) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424565) (lf 1044957174105440350) (lf 3424565) (lf 3424565)))) (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 139650057355316) (lf 15637815465) (lf 15637815465)) (node (lf 48933972254741) (lf 1022408384810631188) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 972880883672088598) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 1080962874132037639) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 17046683724) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029675210) (lf 1022431475763118118) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1040507) (lf 936852087592583204) (lf 1040507) (lf 1040507))) (node (node (lf 7969822190145161576596) (lf 126452897726540) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1135011022429913260) (lf 8855446063959214129210) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 140752723886174) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 140750643232836) (lf 3260685) (lf 3260685))) (node (node (lf 1319057) (lf 1144052852743716988) (lf 1319057) (lf 1319057)) (node (lf 14564270279) (lf 9298185951520720978006) (lf 14564270279) (lf 14564270279)) (node (lf 811051) (lf 107764756545550) (lf 811051) (lf 811051)) (lf 3522881))) (node (node (node (lf 335889) (lf 3219847) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 963869282075836468) (lf 1417261) (lf 1417261)) (node (lf 103367511405016791359471638) (lf 1022425977131155478) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1728691) (lf 936852086921494554) (lf 1728691) (lf 1728691))) (node (node (lf 3422773267) (lf 14630838362) (lf 3422773267) (lf 3422773267)) (node (lf 101716973740197) (lf 123159932829786) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101321435) (lf 124807187726392) (lf 15101321435) (lf 15101321435)) (node (lf 141304224522429) (lf 140750106181670) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698373275) (lf 131950321729620) (lf 14698373275) (lf 14698373275)) (node (lf 4765294659) (lf 1144031961552699468) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 1153003977374351372) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211543) (lf 1153029269497610302) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 9372026973210245202010) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 17181671438) (lf 8389533805) (lf 8389533805)) (lf 3490125))) (node (node (node (lf 1384601) (lf 8926167047) (lf 1384601) (lf 1384601)) (node (lf 130303739076749) (lf 9298140896832749518900) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798002144061571222) (lf 1022407286104293408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 990893083829141536) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981044251920580612) (lf 102263507484730) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424645268) (lf 138553901154406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843297) (lf 17181925564) (lf 1843297) (lf 1843297)) (node (lf 1153061709118423230) (lf 990896383437815856) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14832607393) (lf 1026940570734198874) (lf 14832607393) (lf 14832607393)) (node (lf 97926681079912863791333380) (lf 1144040757645852748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108013067185963174) (lf 990896381021896716) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3195173) (lf 1153043563551637572) (lf 3195173) (lf 3195173))) (node (node (lf 6641602578041397330052) (lf 981879282807242796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14899871942) (lf 9372081021903331885156) (lf 14899871942) (lf 14899871942)) (node (lf 7584211047) (lf 6789194534027151147028) (lf 7584211047) (lf 7584211047)) (lf 3227993))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 1144008871808499756) (lf 1368103) (lf 1368103)) (node (lf 62128917192781) (lf 1022408384273760268) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 8560117993903508357140) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812045835) (lf 94566926155820) (lf 1812045835) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 9298167918430513791028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348821) (lf 1022424878290599968) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 140750106132512) (lf 17114783975) (lf 17114783975))) (node (node (lf 810731505810817156) (lf 963872583899070522) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 102260219150394) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457315920) (lf 1022435875822960708) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249067249) (lf 1153030368069730352) (lf 17249067249) (lf 17249067249))) (node (node (lf 846764701211852940) (lf 1135026961925505114) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1026930679425286276) (lf 1135024762163740756) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 990906276626694156) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211559) (lf 140752253927494) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 3825606697) (lf 9298194935630231552044) (lf 3825606697) (lf 3825606697)) (node (lf 5839167571) (lf 124807723646990) (lf 5839167571) (lf 5839167571)) (node (lf 1085497268139327664) (lf 1153049057888632852) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11611021453) (lf 981883683873701940) (lf 11611021453) (lf 11611021453)) (node (lf 11879686313) (lf 131953878499386) (lf 11879686313) (lf 11879686313)) (node (lf 12765696389844703002698) (lf 1022431475628900388) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17248886969) (lf 6789194542823244169252) (lf 17248886969) (lf 17248886969))) (node (node (lf 5972959257) (lf 5637767175) (lf 5972959257) (lf 5972959257)) (node (lf 9224218816401005428890) (lf 8265105217603160948794) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345474209) (lf 140752723771472) (lf 141302345474209) (lf 141302345474209)) (node (lf 3547567) (lf 990900782021263416) (lf 3547567) (lf 3547567))) (node (node (lf 104464343318678) (lf 1135032459349426276) (lf 104464343318678) (lf 104464343318678)) (node (lf 5436416071) (lf 8265123247394833252438) (lf 5436416071) (lf 5436416071)) (node (lf 15638241449) (lf 792721498568917006) (lf 15638241449) (lf 15638241449)) (lf 3309881))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 3959775267) (lf 8264979113515059462196) (lf 3959775267) (lf 3959775267)) (node (lf 12544308436063486509076) (lf 1022431474555158548) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007251) (lf 990900779739562006) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 1144013270459334708) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 15435874388) (lf 12550824099) (lf 12550824099)) (node (lf 15101305051) (lf 140754334040102) (lf 15101305051) (lf 15101305051)) (node (lf 2056411) (lf 1153029267752779812) (lf 2056411) (lf 2056411))) (node (node (lf 1270064574753816586) (lf 139646903238732) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 17114325179) (lf 9371972912422530613306) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 120955674411020) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 999913479102775376) (lf 3244303) (lf 3244303))) (node (node (lf 15100813457) (lf 8264952087519248678956) (lf 15100813457) (lf 15100813457)) (node (lf 14564335817) (lf 8412724223781565628506) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 120959030247438) (lf 2056429) (lf 2056429)) (lf 3260741))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 11068532857727317475340) (lf 1144013269855010868) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122610110881943) (lf 140754333909014) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564565) (lf 1153035864151556122) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 139652607492186) (lf 103916265447589) (lf 103916265447589)) (node (lf 17114603743) (lf 124809335210040) (lf 17114603743) (lf 17114603743)) (node (lf 9335178535360133824700) (lf 990893084902883376) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10403094669) (lf 139646903238740) (lf 10403094669) (lf 10403094669)) (node (lf 14161584323) (lf 1135026961187029068) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1153009474932572172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195163) (lf 999920076306759742) (lf 3195163) (lf 3195163))) (node (node (lf 88253503491431971867082756) (lf 8264979109117012951084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124497688531386436) (lf 9371972933313251541088) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693613) (lf 6789077440436839301140) (lf 7315693613) (lf 7315693613)) (lf 3260753)))) (node (node (node (node (lf 286731) (lf 3162463) (lf 286731) (lf 286731)) (node (lf 11342766243) (lf 9298122878036193493036) (lf 11342766243) (lf 11342766243)) (node (lf 12396644407632368042000) (lf 1022431474018287628) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13577312605488242360368) (lf 999902481302142996) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2885902347) (lf 1080958476085460999) (lf 2885902347) (lf 2885902347)) (node (lf 104465417191590) (lf 9371972909123995729972) (lf 104465417191590) (lf 104465417191590)) (node (lf 103971162662587912732344344) (lf 124809335013408) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249001689) (lf 1153029267484344352) (lf 17249001689) (lf 17249001689))) (node (node (lf 14429659287) (lf 1008908580172857402) (lf 14429659287) (lf 14429659287)) (node (lf 32439015923739) (lf 1026922976333365306) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025212121) (lf 140752723673156) (lf 123710025212121) (lf 123710025212121)) (node (lf 17249050849) (lf 999920075367235632) (lf 17249050849) (lf 17249050849))) (node (node (lf 990895282450497676) (lf 1026943869403299936) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12027664485213765386246) (lf 1144034160575987796) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129454227497) (lf 1044956069225103372) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375405) (lf 999920077514719312) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 12080218164) (lf 11879653543) (lf 11879653543)) (node (lf 6107586579) (lf 15235514382) (lf 6107586579) (lf 6107586579)) (node (lf 958547) (lf 1153009475603660822) (lf 958547) (lf 958547))) (node (node (lf 148435143614470) (lf 1026919680013271092) (lf 148435143614470) (lf 148435143614470)) (node (lf 16174686353) (lf 14362001484) (lf 16174686353) (lf 16174686353)) (node (lf 104576584825607806998102042) (lf 140752723410980) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153056760913526968) (lf 990888686051000356) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12416393367) (lf 119855827861580) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021045) (lf 9371909862027747311674) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345375905) (lf 1044959922616074328) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227913) (lf 1044956072177893432) (lf 3227913) (lf 3227913))) (node (node (lf 122058542678166) (lf 1080990363332509798) (lf 122058542678166) (lf 122058542678166)) (node (lf 5973286981) (lf 9371927891819419615318) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 140748494503950) (lf 909421) (lf 909421)) (lf 3473723))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 981883680853688372) (lf 12550774955) (lf 12550774955)) (node (lf 65427317923927) (lf 140752723279892) (lf 65427317923927) (lf 65427317923927)) (node (lf 2023635) (lf 999920073622405142) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 1089612) (lf 14027071633) (lf 14027071633)) (node (lf 31339638579221) (lf 119861129461846) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826911) (lf 1022425978875985968) (lf 1826911) (lf 1826911)) (node (lf 1711436586065756268) (lf 1044956070835716132) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1794203) (lf 119855827861588) (lf 1794203) (lf 1794203)) (node (lf 4228259873) (lf 123151745450060) (lf 4228259873) (lf 4228259873)) (node (lf 59930430971941) (lf 7231790286609372577804) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178773) (lf 1044953873423073368) (lf 3178773) (lf 3178773))) (node (node (lf 87650737709102135901454371) (lf 11543412780) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6107537483) (lf 9371954915616207143002) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 140750776483854) (lf 1859755) (lf 1859755)) (lf 3260743))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 103915460059277) (lf 8855401024664405458996) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609976631447) (lf 124807187480602) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007269) (lf 140752253567002) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 16912523388) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 138553498501216) (lf 134702591025301) (lf 134702591025301)) (node (lf 17114587355) (lf 124807724630084) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544902398014) (lf 882808892869345328) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14832328845) (lf 1026938371845161046) (lf 14832328845) (lf 14832328845)) (node (lf 1613893) (lf 1080987063388209228) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 990888684440387596) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211553) (lf 7674737355146901635140) (lf 3211553) (lf 3211553))) (node (node (lf 99517413499043) (lf 94563637755948) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124497688531337228) (lf 9298240000213807661152) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177957) (lf 6493974571253223391252) (lf 16175177957) (lf 16175177957)) (lf 3473749)))) (node (node (node (node (lf 548899) (lf 3375457) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 8855419034664868462636) (lf 1384489) (lf 1384489)) (node (lf 16174948553) (lf 140752723214348) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347121) (lf 990899680093700116) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13624369291) (lf 1144008871808172039) (lf 13624369291) (lf 13624369291)) (node (lf 12752076966) (lf 9372080995515052818484) (lf 12752076966) (lf 12752076966)) (node (lf 15101272279) (lf 140754333990944) (lf 15101272279) (lf 15101272279)) (node (lf 16577667257) (lf 990910676015448096) (lf 16577667257) (lf 16577667257))) (node (node (lf 1677910037) (lf 1135009369000722437) (lf 1677910037) (lf 1677910037)) (node (lf 11585104749883086422042) (lf 963872580610719802) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025179345) (lf 1022439174492110918) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162371) (lf 1153049059767681072) (lf 3162371) (lf 3162371))) (node (node (lf 14966595739) (lf 1080987064931844192) (lf 14966595739) (lf 14966595739)) (node (lf 15503794375) (lf 1035953265466703956) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404901) (lf 1153049057351761932) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211569) (lf 999920078051590232) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 126455917625396) (lf 12416524453) (lf 12416524453)) (node (lf 14698569923) (lf 17181925390) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1153018271696814102) (lf 974899) (lf 974899))) (node (node (lf 2214731791) (lf 1035926879402246196) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 15435874380) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 124807187578918) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153055660596461752) (lf 8560118002699601379364) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12416458905) (lf 123154362794060) (lf 12416458905) (lf 12416458905)) (node (lf 139100905971885) (lf 9298140900131284402234) (lf 139100905971885) (lf 139100905971885)) (node (lf 9445746397716005126304) (lf 127558584336488) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178765) (lf 120959031279678) (lf 3178765) (lf 3178765))) (node (node (lf 6509830161) (lf 1135039056419192944) (lf 6509830161) (lf 6509830161)) (node (lf 7047159881) (lf 9371954913417183887446) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 140749299908622) (lf 909387) (lf 909387)) (lf 3375425))) (node (node (node (lf 204807) (lf 3252619) (lf 204807) (lf 204807)) (node (lf 1400971) (lf 1080962874132234292) (lf 1400971) (lf 1400971)) (node (lf 52232641372183) (lf 1022408384944848918) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 846773497304055834) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 14362386518) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530132) (lf 131955757547606) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 69825364451415) (lf 1044959919931719728) (lf 69825364451415) (lf 69825364451415)) (node (lf 208915598835820) (lf 1153018272770555942) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 12550627475) (lf 126452763508820) (lf 12550627475) (lf 12550627475)) (node (lf 175926021586976) (lf 139646433132620) (lf 175926021586976) (lf 175926021586976)) (node (lf 107598678076771388835266596) (lf 1153002877862707212) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293461) (lf 1044957171957956702) (lf 3293461) (lf 3293461))) (node (node (lf 12013854883) (lf 125355869110316) (lf 12013854883) (lf 12013854883)) (node (lf 1663171) (lf 9371972930014716657754) (lf 1663171) (lf 1663171)) (node (lf 1126029664382959786) (lf 140751984590862) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3391821))) (node (node (node (lf 1253521) (lf 3506559) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 8412697181293080428596) (lf 103915728511117) (lf 103915728511117)) (node (lf 135804116066455) (lf 124809334964250) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 7674638256163890004000) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801122323) (lf 17046683655) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 138553766936676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827031) (lf 15235514556) (lf 1827031) (lf 1827031)) (node (lf 141304358756543) (lf 999902483181191216) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14832378005) (lf 1135024762902249558) (lf 14832378005) (lf 14832378005)) (node (lf 55531042054213) (lf 1135032458745249868) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608413863) (lf 936852085981970444) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359011) (lf 1153040265016705092) (lf 3359011) (lf 3359011))) (node (node (lf 125905692598437) (lf 1135001672419475500) (lf 125905692598437) (lf 125905692598437)) (node (lf 122059750981830) (lf 9371981942711529554020) (lf 122059750981830) (lf 122059750981830)) (node (lf 15906676909) (lf 1153009475469443092) (lf 15906676909) (lf 15906676909)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 8855446056262632734764) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353737) (lf 124805575901198) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 1153035863748902932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887652990688889487364) (lf 98965106819124) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288702993) (lf 119859250413626) (lf 3288702993) (lf 3288702993)) (node (lf 15101272265) (lf 124807187562532) (lf 15101272265) (lf 15101272265)) (node (lf 16443580633) (lf 140752253616160) (lf 16443580633) (lf 16443580633))) (node (node (lf 2214797333) (lf 1144016568389681157) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 1080966172667183162) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345474265) (lf 1022435876628267088) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260675) (lf 990896383974686776) (lf 3260675) (lf 3260675))) (node (node (lf 12819062935) (lf 1144037459110920199) (lf 12819062935) (lf 12819062935)) (node (lf 15503909063) (lf 1135033558256894036) (lf 15503909063) (lf 15503909063)) (node (lf 15638257865) (lf 891795194289242126) (lf 15638257865) (lf 15638257865)) (node (lf 3473717) (lf 140752388325470) (lf 3473717) (lf 3473717)))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 837768491838160948) (lf 15637881001) (lf 15637881001)) (node (lf 12544308436063486623812) (lf 1022413882368851988) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 111830139851395718072385586) (lf 120958896750614) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473613) (lf 1080962875676033076) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 14362001492) (lf 3959840803) (lf 3959840803)) (node (lf 9224371956933029675162) (lf 1022435873809694758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007707) (lf 120958896865316) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 131950321729612) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9298167921729048674362) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 140753059471464) (lf 843875) (lf 843875)) (node (lf 3293453) (lf 120959568150598) (lf 3293453) (lf 3293453))) (node (node (lf 1843361) (lf 1144052852273938439) (lf 1843361) (lf 1843361)) (node (lf 15638012103) (lf 9371972927815693402198) (lf 15638012103) (lf 15638012103)) (node (lf 1007659) (lf 114361826410510) (lf 1007659) (lf 1007659)) (lf 3547567))) (node (node (node (lf 598033) (lf 3375485) (lf 598033) (lf 598033)) (node (lf 24741897609229) (lf 1008905279020630068) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110882003) (lf 1022435872735952918) (lf 122610110882003) (lf 122610110882003)) (node (lf 9224480056518695862450) (lf 120958896783386) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570256915) (lf 15033491552) (lf 5570256915) (lf 5570256915)) (node (lf 101716973740181) (lf 125358956118106) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101321431) (lf 1022424879901212728) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131228) (lf 1153029267886997542) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10805797013) (lf 131948912214023) (lf 10805797013) (lf 10805797013)) (node (lf 5570617411) (lf 1008926169741606988) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041039229124) (lf 1153006176397639692) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227927) (lf 990900782423916606) (lf 3227927) (lf 3227927))) (node (node (lf 55528894275619) (lf 139649520484396) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698504331) (lf 9372081016405773746266) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 1044957166320730126) (lf 7584194637) (lf 7584194637)) (lf 3539277))) (node (node (node (lf 1646745) (lf 810742499852582956) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 9371927873127721943092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9076770979996205891734) (lf 1022408385615937568) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 1153022670414479392) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980840614172431630340) (lf 102259682131975) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 139653412798566) (lf 1515577) (lf 1515577)) (node (lf 53332690018385) (lf 1022424880303865918) (lf 53332690018385) (lf 53332690018385)) (node (lf 1148555360443547838) (lf 1153025970023153712) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12684796045) (lf 1026940570868416602) (lf 12684796045) (lf 12684796045)) (node (lf 97926681115941660810297348) (lf 1144046255204073548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1044962122311188646) (lf 7674728317161321299980) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3227941) (lf 1153049061109858372) (lf 3227941) (lf 3227941))) (node (node (lf 8412490009117514285188) (lf 1008900880974118956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14899822790) (lf 9372081023002843512934) (lf 14899822790) (lf 14899822790)) (node (lf 8523751535) (lf 990888684977258516) (lf 8523751535) (lf 8523751535)) (lf 3277145))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 155655) (lf 155655)) (node (lf 1324080283297005574) (lf 8043744281021662281772) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 53331750395921) (lf 1022418279878557708) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488510992464) (lf 936852086518841364) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2885787659) (lf 963864887317676076) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488437388) (lf 9371954894725486215220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348809) (lf 1022425977802244128) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783959) (lf 990896382364074016) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 981886982408585274) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 963872580610654266) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457315872) (lf 124809335308356) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 17249067233) (lf 990906279042613296) (lf 17249067233) (lf 17249067233))) (node (node (lf 990879889287708812) (lf 1144034161180262490) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 125357547602052) (lf 1144031961552699476) (lf 125357547602052) (lf 125357547602052)) (node (lf 57731273498697) (lf 1153035863212032012) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227943) (lf 1153049061244076102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 9371981911925203976236) (lf 7046832169) (lf 7046832169)) (node (lf 6107603027) (lf 124807857881102) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011597390000) (lf 846761402407534614) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 774698310208405636) (lf 1008905279020367877) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 138550948364346) (lf 11879686289) (lf 11879686289)) (node (lf 12765696389844703002650) (lf 1022435873675477028) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17248755897) (lf 846773497975144484) (lf 17248755897) (lf 17248755897))) (node (node (lf 5973155865) (lf 9060384844) (lf 5973155865) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 8412679170193105797178) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345441489) (lf 140754334384208) (lf 141302345441489) (lf 141302345441489)) (node (lf 3383707) (lf 990906279579484216) (lf 3383707) (lf 3383707))) (node (node (lf 122056529363094) (lf 1135032459483644004) (lf 122056529363094) (lf 122056529363094)) (node (lf 5973286983) (lf 8412697199984778100822) (lf 5973286983) (lf 5973286983)) (node (lf 16175145161) (lf 936836688792256526) (lf 16175145161) (lf 16175145161)) (lf 3359035))) (node (node (node (lf 122887) (lf 3506545) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 8855274923874838855732) (lf 3959775243) (lf 3959775243)) (node (lf 1761367) (lf 1022435872601735188) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 990906277297782806) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 12483338298) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 16107044948) (lf 12550824083) (lf 12550824083)) (node (lf 16980353243) (lf 1022418282294476848) (lf 16980353243) (lf 16980353243)) (node (lf 2056379) (lf 990906278237306916) (lf 2056379) (lf 2056379))) (node (node (lf 1269907) (lf 139647037456460) (lf 1269907) (lf 1269907)) (node (lf 2089151) (lf 9372026955618059157562) (lf 2089151) (lf 2089151)) (node (lf 1859779) (lf 140746883710988) (lf 1859779) (lf 1859779)) (node (lf 3260687) (lf 140751448539216) (lf 3260687) (lf 3260687))) (node (node (lf 2617548835) (lf 8855247897879028072492) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 8486511200076538052698) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 140750239547406) (lf 1941707) (lf 1941707)) (lf 3342661))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 97318390292645) (lf 8043744285419708792884) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804250415303) (lf 1022405086678351898) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 990910675612794906) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111059) (lf 16107217008) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447573) (lf 125359358771296) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070935) (lf 1044959920468590648) (lf 14967070935) (lf 14967070935)) (node (lf 2089087) (lf 8191183127821809025072) (lf 2089087) (lf 2089087))) (node (node (lf 12684845205) (lf 139647037456468) (lf 12684845205) (lf 12684845205)) (node (lf 14161600707) (lf 1144034160575987788) (lf 14161600707) (lf 14161600707)) (node (lf 65427989127239) (lf 8191093036038052151308) (lf 65427989127239) (lf 65427989127239)) (node (lf 3244315) (lf 140752253861950) (lf 3244315) (lf 3244315))) (node (node (lf 88255274378863047984037892) (lf 8855274919476792344620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12248998395249496195084) (lf 8855473106447699329120) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501005) (lf 846759203250028564) (lf 8389501005) (lf 8389501005)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3244383) (lf 548875) (lf 548875)) (node (lf 15503532199) (lf 9371909854331165917228) (lf 15503532199) (lf 15503532199)) (node (lf 12396716465226405969936) (lf 1022435872064864268) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312604388730732592) (lf 140750106034196) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403029131) (lf 1135001673023848492) (lf 10403029131) (lf 10403029131)) (node (lf 11812552870) (lf 9298194940028278063156) (lf 11812552870) (lf 11812552870)) (node (lf 12691760790363645214744) (lf 1022439171941974048) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249001657) (lf 1153030366995988512) (lf 17249001657) (lf 17249001657))) (node (node (lf 14429642899) (lf 1026922978548154426) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909034) (lf 1080966172667117626) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025212113) (lf 140754334285892) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224686305) (lf 1044956071641022512) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 990895282853150860) (lf 1035951068658057312) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12027736542807803314182) (lf 1026943867054456916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282128667113555558440) (lf 140752253452300) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440941) (lf 140752254009424) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 12080283700) (lf 12416524455) (lf 12416524455)) (node (lf 14698602707) (lf 124809468690446) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 1153012774138593302) (lf 958515) (lf 958515))) (node (node (lf 148435076464646) (lf 1026919677798285319) (lf 148435076464646) (lf 148435076464646)) (node (lf 132503030833321) (lf 14630469708) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610379350227) (lf 140754334023716) (lf 122610379350227) (lf 122610379350227)) (node (lf 1153056760913395896) (lf 8560081973902582349860) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14563877015) (lf 123151745384453) (lf 14563877015) (lf 14563877015)) (node (lf 12685107373) (lf 8265123232001670463546) (lf 12685107373) (lf 12685107373)) (node (lf 9445746397716005191888) (lf 140752723837016) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260681) (lf 140752253812792) (lf 3260681) (lf 3260681))) (node (node (lf 122058542629014) (lf 1135033558861054054) (lf 122058542629014) (lf 122058542629014)) (node (lf 7047028805) (lf 8412724221582542372950) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 140748628738062) (lf 893003) (lf 893003)) (lf 3506491))) (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 1008905279020564532) (lf 11611234443) (lf 11611234443)) (node (lf 52232775720983) (lf 140754333892628) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 140752253534230) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 1105996) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 123159664394326) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690034775) (lf 1022431476434206768) (lf 53332690034775) (lf 53332690034775)) (node (lf 208915598884980) (lf 140752253648932) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 12550627475) (lf 123154362794068) (lf 12550627475) (lf 12550627475)) (node (lf 3825606689) (lf 125351037141068) (lf 3825606689) (lf 3825606689)) (node (lf 57731139018789) (lf 7674512144379207122956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 140751985410136) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 117659287601196) (lf 11208532131) (lf 11208532131)) (node (lf 5167996939) (lf 8486529214475047567450) (lf 5167996939) (lf 5167996939)) (node (lf 2056395) (lf 120960238354446) (lf 2056395) (lf 2056395)) (lf 3293511))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 103915728511141) (lf 9298122882434240004148) (lf 103915728511141) (lf 103915728511141)) (node (lf 118211661586583) (lf 1022424877887946778) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007221) (lf 1153049058291286042) (lf 2007221) (lf 2007221))) (node (node (lf 14161240211) (lf 16912539772) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 139653010145376) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827035) (lf 124807858847814) (lf 1827035) (lf 1827035)) (node (lf 14093884496544365527102) (lf 936852088397889584) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14832607387) (lf 1035945571099918422) (lf 14832607387) (lf 14832607387)) (node (lf 46734412128323) (lf 1135030259721961548) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118798918) (lf 1153018271025725452) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244321) (lf 8560181070686570725444) (lf 3244321) (lf 3244321))) (node (node (lf 125905692565667) (lf 981879282807177260) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027415751) (lf 9372026976508780085344) (lf 14027415751) (lf 14027415751)) (node (lf 16980517101) (lf 6789122476433113088020) (lf 16980517101) (lf 16980517101)) (lf 3490133)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 9298140892434703007788) (lf 2751782949) (lf 2751782949)) (node (lf 16175079633) (lf 140754333827084) (lf 16175079633) (lf 16175079633)) (node (lf 132507057660081) (lf 1153029266679037972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 909820593553113227) (lf 1144008872412823596) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 1450033) (lf 12482871354) (lf 1450033) (lf 1450033)) (node (lf 123709622509721) (lf 1022408385884373028) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248985321) (lf 1153040262600785952) (lf 17248985321) (lf 17248985321))) (node (node (lf 2214797335) (lf 1135009369605242938) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559987) (lf 981886979388637242) (lf 105016045559987) (lf 105016045559987)) (node (lf 123710025179297) (lf 1044959921408114758) (lf 123710025179297) (lf 123710025179297)) (node (lf 3187075) (lf 882808893406216248) (lf 3187075) (lf 3187075))) (node (node (lf 12819112087) (lf 1135030260326170720) (lf 12819112087) (lf 12819112087)) (node (lf 127008023060679) (lf 1080989262411497556) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257893) (lf 828743699054886926) (lf 15638257893) (lf 15638257893)) (node (lf 3309873) (lf 140752254074968) (lf 3309873) (lf 3309873)))) (node (node (node (lf 106501) (lf 3359083) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 131953475846196) (lf 15637749925) (lf 15637749925)) (node (lf 14698569875) (lf 1022405086275698708) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 990893083158052886) (lf 811091) (lf 811091))) (node (node (lf 3288473615) (lf 1080962874132037637) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 16107044940) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 1022424878693253158) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056315) (lf 1153022670682914852) (lf 2056315) (lf 2056315))) (node (node (lf 14563942553) (lf 125353251864652) (lf 14563942553) (lf 14563942553)) (node (lf 16980091061) (lf 9371927876426256826426) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397715736690848) (lf 17181728988) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3195149) (lf 140750240579646) (lf 3195149) (lf 3195149))) (node (node (lf 1297089471455625232) (lf 1135039056553410672) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13490512069) (lf 8486529212276024311894) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 120958627545102) (lf 909355) (lf 909355)) (lf 3408193))) (node (node (node (lf 598023) (lf 3449251) (lf 598023) (lf 598023)) (node (lf 12550758563) (lf 1135006070465986612) (lf 12550758563) (lf 12550758563)) (node (lf 103367511432038939215151174) (lf 124807187447830) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 990888685379911706) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 14362001415) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 138552827412566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1576329145255452758) (lf 140752723509296) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141304224719037) (lf 8560118003799113007142) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 126452897726548) (lf 14698111123) (lf 14698111123)) (node (lf 175925618933792) (lf 981902372551442508) (lf 175925618933792) (lf 175925618933792)) (node (lf 130307766132933) (lf 846759202713157644) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326229) (lf 140752388063326) (lf 3326229) (lf 3326229))) (node (node (lf 12013887651) (lf 126455380754476) (lf 12013887651) (lf 12013887651)) (node (lf 1794251) (lf 9298194960918998990938) (lf 1794251) (lf 1794251)) (node (lf 1941613) (lf 122060555403278) (lf 1941613) (lf 1941613)) (lf 3440973))) (node (node (node (lf 1384593) (lf 3539327) (lf 1384593) (lf 1384593)) (node (lf 130304812916909) (lf 8486484157588052852788) (lf 130304812916909) (lf 130304812916909)) (node (lf 9076798002144061571270) (lf 1044959918455324698) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 990888685782564896) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 17046757502) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 139653278580836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17114587351) (lf 127558584074344) (lf 17114587351) (lf 17114587351)) (node (lf 1153061709118619870) (lf 1044938479454978096) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12684894349) (lf 1144031962157006934) (lf 12684894349) (lf 12684894349)) (node (lf 55531042086981) (lf 1144039658134208588) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 999902480765272076) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424547) (lf 999920076709412932) (lf 3424547) (lf 3424547))) (node (node (lf 125906229469349) (lf 1144008871808434220) (lf 125906229469349) (lf 125906229469349)) (node (lf 13960298694) (lf 9298240002412830916708) (lf 13960298694) (lf 13960298694)) (node (lf 16980484269) (lf 6493992585651732906004) (lf 16980484269) (lf 16980484269)) (lf 3178841)))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 9298167914032467279916) (lf 3288670245) (lf 3288670245)) (node (lf 132506252353681) (lf 124805710135310) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419117745) (lf 1153040261795479572) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9887797105876965343236) (lf 98961684070407) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703085) (lf 123157785346106) (lf 7583703085) (lf 7583703085)) (node (lf 15101272217) (lf 138001327095844) (lf 15101272217) (lf 15101272217)) (node (lf 16443580601) (lf 1153043561135718432) (lf 16443580601) (lf 16443580601))) (node (node (lf 3825410069) (lf 1144016568389681159) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029098) (lf 1135009369000935482) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890961569) (lf 124809335406672) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293443) (lf 8560145035292481929272) (lf 3293443) (lf 3293443))) (node (node (lf 14966546583) (lf 1144037459715145824) (lf 14966546583) (lf 14966546583)) (node (lf 8486466154191170060422) (lf 1144040757645852756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 140747554865166) (lf 15638257833) (lf 15638257833)) (node (lf 3522869) (lf 140753059414120) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1155205) (lf 3375473) (lf 1155205) (lf 1155205)) (node (lf 8560118009301034123428) (lf 837768492375031860) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12544308436063486623764) (lf 1022418280415428628) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023669) (lf 999902481436360726) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 1135006071070359604) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 14630469716) (lf 12550840499) (lf 12550840499)) (node (lf 9224371956933029609626) (lf 124809335062566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007675) (lf 140750106165284) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707987) (lf 131950455947340) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341883) (lf 9371954898024021098554) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 140754334580840) (lf 811075) (lf 811075)) (node (lf 3326221) (lf 140750777450566) (lf 3326221) (lf 3326221))) (node (node (lf 15100813465) (lf 1144052852877934716) (lf 15100813465) (lf 15100813465)) (node (lf 14027399365) (lf 9371981935014948159574) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 14765490190) (lf 614443) (lf 614443)) (lf 3359043))) (node (node (node (lf 598041) (lf 3391869) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 1026919677798547508) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441748167) (lf 124809334931478) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 140750106083354) (lf 8389566565) (lf 8389566565))) (node (node (lf 10134659219) (lf 15301910628) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995749) (lf 126458467762266) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101321431) (lf 1022425979412856888) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131196) (lf 990906278371524646) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805797005) (lf 131950455947348) (lf 10805797005) (lf 10805797005)) (node (lf 97322144410151951708749891) (lf 1026940568519524428) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074085041039229092) (lf 6493974566855176880140) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277079) (lf 1153035866567475262) (lf 3277079) (lf 3277079))) (node (node (lf 55528357437477) (lf 837764094328520748) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 8486529217773582450784) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 140752387293198) (lf 7584194605) (lf 7584194605)) (lf 3178833))) (node (node (node (lf 1646761) (lf 11543814188) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 8412724202890844700724) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9076798002144061472918) (lf 1022413883174158368) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089207) (lf 882808891795603488) (lf 2089207) (lf 2089207))) (node (node (lf 10182981059645284720644) (lf 102263641702458) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825639465) (lf 138554572243056) (lf 3825639465) (lf 3825639465)) (node (lf 53332690018337) (lf 140754334236734) (lf 53332690018337) (lf 53332690018337)) (node (lf 17249067261) (lf 990899681972748336) (lf 17249067261) (lf 17249067261))) (node (node (lf 14832279693) (lf 1035947770123173978) (lf 14832279693) (lf 14832279693)) (node (lf 125907571876035) (lf 1144052852273938508) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076843046387410583718) (lf 990899679556829196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260709) (lf 8560226107782356140102) (lf 3260709) (lf 3260709))) (node (node (lf 8412526037914533249156) (lf 1035922479140995116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712209) (lf 124803965108236) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 1153018271562596372) (lf 8523735143) (lf 8523735143)) (lf 3342681))))))
set_option maxRecDepth 524288 in
private def p31514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192405490a90d5d2c3669c86c50995269e4be897b0101079e03181e70f531dec39546ef85520cea054c0a90d5216642d389a70dde2c343d48b95992a05ec69c47a99a621ea469c8181189e10ec6878389808a0e223d4ccd90d861adc3638b1b17322e541a687a920bd1cbe39780fb107a1d4a812c49319ff018c81287fc961b42944d380a90c3a33fc14b85990b4e0bf41c48b0c9f5f1cb442a87e2961b305c69386c30d8e343c1f18b73161a2ddc19f8faf20bd33fe6938045007e343c60b83e3126d02a64d386490c82188c31086ab019e0f1409c8d3f05521b0c11c909d0d8e0cec16582e5195e088c0548cff21560cfc48750ab8ba2404414a40a9851230d466281c70152305c852c1831a7102a60238037010602cc05481e90e8a1df642a877ca13b26a44d58080934f194436386410b424274311855f04de0cea377c6b70d862fec3628bd30d8e2d0c19f86490c821bbc35786ad0b52169c2cc8bf3214a189c4d389a521520ab404050a98d8a127c2658d38a14b19e42ff89a7134a105c20d8be316ea020426883cd09361bc45dd886f10064222377c9a7134a1bbc3138623047a169c85290a788360202852c6ef0c46166436385d1060e0cec1478fff214734e40c182808ddf269c4d286490c820a5c11c86ef0c3a033c35583c5213d1bbe17e86c317f61b1c5a1833f0d8a2f4c31085990d522fcc2ff90a317c61bbc7d7cfaf06a1428e0de90a189c614da84fc1390101202633d84d50852129c404881d0f5e21d418985b70de1427632886490cde168435682e50abd426e1218312a1330aa41484ffb9f6a19847fd509782963ef61978fbca0af1b0c82b50958f621ef44055093848609140f246ef8d7a134437747f390ae1fca848c1390472033c040508f8f7a1ec2415c84510551bbe19f86eea11b0e742bc486b90d61e9c375c6bb0dd618d4187508b9fe22172844c429099e1292843c0cf084201fc159508590c2205a841c6790bfe1ba2840c5cb0cae130283fc3c301011d8e42c8762a0fb40940314fa78d8e174c12b82591f4d1e9640987a48e4f1c9c3c6507b8bfa1ba283cc83b0b8141de1eb85d4a0eb1a1c37b50518d8e196c16282c720a2130a838c6c720e212f2839c6c7098a054c25f84bd0ba641c632d83268e431c8442f50418d7a0f342f39040a0df1b1c12983430dfa193c193506d90da2002835c6bb0ddd0c8636383209037217c43087b68e471c8c40d5069890a116282cc5e920b21ba21a2c6c7068a1bf2833c6c706820c9a832c6c702b64122831c5e70d9511fe3c6826288f311fc3268478a0c30f641ea80348d971aec365903320bf1aec33c85ff0dd515ce29e8572a0bb15141ce86890b01416e2f386d58cc21b5282cd0330da1415e1a186f8906f1c9c41b85c08da71b4c2e0885d10da20da82ac7231011200e4308802a0a70f74828c3db0069413e3748fed9fda200a04ac09506d203bc01a504d853e1822414c82910e1412e2a385490069412621784eb09851f6642287d8a08f1824822c85f10c2210238bc7170e8202aa821cfad107d41064378721100621ac393885d0d9618b425245618b8e15142b0855f072a18fc2bc503f8bfa40f635d86ea8ac3171c1ea8560a0770a7c30550398d8e0d04129902ca06f150c33885f30abd40d61298341052140ce814886a9053215c4144839907217022b0c3810ac11ba635d86e8a06312941f4902f900221b43e9502d82960c9a815c801205321b442e502781be0412812c83d0e5d0bee021822b039e07fa178c2f10c8e0bea811c74f2043216c3b640e5885e12f2071c0e501c6197280fc2bf063d407602081310101406e2ba83bd201d40660e781fca02f19bc17a43838a86151c1c15015845a08ac13f501384920a3a807c051201d4046028822f0101403e1098033073d403630c8420a017014c1de8080a0133a843028e92a00f09d415950058612400e33782f8a00305c40bb82f88ef7216c3bd401d80a200727ffc22b00a2073c109401d842600740404001801e00140008063071a1ca43e4c8590f913ff642e86d29ff716bc3694ff98d8217cc33886de9fef0f1c0404ff580ea128222bc425090a115a7f9c15702b200d27f8c86d0f4d3fbe7ea85049fdb1c844374fa59f4a130a7f5c39900691ea6435886f0e4e1c8442e87a90d9e18bc7e94fc38a76199c2f28fc29fd30afc17c44458a76178c1bb844505a215527f3c801084e0ddc39387e908793f9627a81a69fc702640ed82849fc31b042fb83390cd61b7a7efc4c7029a1b0427783d7097d3f7624285049fb7150c2ae432186420c8c32385c90dc93f663ae88550e893ee63628fb88f7721dc1aa87258e4a1eea7ebc3c10d553f567d688149fa71b442d8830e9fa31b1421784e707ae12ea7e7c6c5085e139c1eb84c29f9b198c2f486cc9f971aec7e54fc58d763f14393885d1f821ea4390886f1f971bb4377862b0b5a1b327e0c3110c5e3f027e4c86f1f8f21843d44fc58d761e9c43583110c6a1bb27e1c1e30aa93f0618985b10d993efe35d880110061c9c390885d10de1b2c2d686e89f7b09341914fbb8e8221643ef4fb987ae10bc2614fb78b8221bc41cc86110713ed635e8fb3884e12927d8c361076e19b41c24faf8f6a3eb6436886a9f5717a43684fa98982196c1924fa789823e9621a843700693e8e03a807b0565) (ReplayFast.packedGroup 6 0x331624e8cc4a053193c3238ffd8d561ab409c83089fd3126c23c4fb380d200940ff49238b4e105431047b18f621ef4491486b85fa0b4a42fd08510bd1e9e35c886a8e4f1c9c3d34ec18c8a11843574d318a76207c3cc855305a6160c17e86ac993f197c2f086b91ff926ee32f85e10d9b1ae436649558a8a26ea412c67f0df11dce022811311be23b43b98825008a044c64f8955161b0cfc4634955808601147608b0d0b32255264fc04502260cf458685450d0234c23b9c0a90ee623ca412cc9f104a2262693c67f20ad2096165890100de01c4412833b0612349a7d7c2d304c23dae3ce8791908a1e42412c0a904a60d04412864f20592096022811311be01bc16580710612094c4768901015220943568647205920962f086b90cc61b344328845104a14ec2c1855303c621fa698c5990af60a244c14d278082010c68dcebf1c1e0b4478d4d0f988232741688cda993f0cac64ac041008619bc7f44b0d91be197c5864c65882e0fea60bc76302852c3646f88e10bc21b2a367c6b90d9d26ee2cc86810af526be13485d4932f105c31349838b32188a4b0c42909aa129a435c6cd205221aa4aacf6b0a9e3d6a4a5c4d50dd12516434872506a1250621d90da9273117c32e4931840a0a32495c2c90cb9248e43b905e922f0b4c488c825108a1e72480c03f00860aa4124828091f7208c42b878e911f078c64e4883842e3302400d0d700c5028603190d701411fee15486228ee719fc1a386f88da73fc43da46b7900221b440a85048b8340bc1f241138a8619b42d0855c8153174405489110226010c01f86b70b8200fc022877312811ade089803f008a24442cc858301521b0c35b86c70bc2197c36987fb0ee624e447d883b867e1b2a3fdc65f0bc214ec4a287fb12c91b4e0548113007e010c48885d10b83187414085990a761b1436186b70d8e220c2f186d3130626ec48b89af111e0f3412185ff0b8220ec4228807082e0f344cb84d11f662582369c5e30b0614ec36286c30d6e1b1c32f8b0d0da5221642288249107251449c8941110624ac33c85ff110a105c498488589a24162369c901110a248c4b289551296090c2ff83cd0da52c3632f85e10a761adc3fdc37718ca15423b9cd271a1e0f8c60b4717808e1c5a056c047015915be2ff856e8e5b215439680628e831f9c0db87b30ee51cde2088faf00c5044e3208649216a24442d481130c4e02a464f8b0d19b216642c186b70caa180464a87370d521d04040813319d6189c15487fa8f53018c3d481e499d7197c2f0853b05ee076c2a98c658d9a313e411885710c51fee36390b68e8333ac0918d270186031c60b8c350106011c055874110b21dac85681b68e6f349c320864919b2325406186af1a620ec4092850308221f8c3ef87e110aa216442d87fb0e821cdc2498491088e31941cf83611a1e00f41bb843b189e34e40bf8c17186a020c04f4c659a3601342288c65025a02040638c17186a020c05550bb825a0202857d0bb0921336669f8caf0d5d1d6642c8758998b127c0404caf826a3312586c5cf1729212e430884b0c79044e0548911216a2c34324864121aa1abc30e85990b52152c66c8d3121a2020480e8113060e04d40968c4f192a319401c80d501820124857821305f600cc6578385043e343c1d6843b0e5f1cbc03150b1836e42c43ae50dba1b603ec3fc874f90b61d3a586c41f1619436e1d68492a1b3018c04e90d7a1721caa86ac61d0d52435c0668ceb21aa336286bc6a90c3a16a46758cd921a2020409b90d5869e3252868c5d12199428e06a810a993f24442d490b50c9217443208c9f0c4e428c35790cd21a22c32810d0210e6d434e1cf83fca1a3127c867c41f01014336028828ea1970adc51c50a39222327c31385990b5242d485190cd2196019c1838135026242bc109802b0d8e0cec3628417014e132c0c750cd993e429e20d8626a147244464f86270b3216a4054854b216a174485190cb01920a0c8538280a1971744864d011051d431e333884d90ae213431e50a785ca07fc01290a6a147174403390af0426073c851827ea18b21543fd50c38ed642fe42c8740a1771fec858c8550edd42be2e8828e993f24442cc85a90b0602a485a86490c82187485786af217642c418382a90d8e43042a58203217e327a860c33f154d327e363833b144a327c54750bf8a761adc2e790bea17b19e42ff847d217a11ea85fc6790bfe0fe41fb90bd899a0e2c37888290add42c62d4861d0b9e0ab485850bb8d8626fc363854b055a0aa40408a2b060e0cec1018a95193f078c64f50af961a244430e90aea173216c39b50b7867633ea69fc137198b032c0404b9580a60fda488c0a9216a194432486410c4618843568b950472033c4888d3f01024044029857b198a26c2488c9111a7f010c0228d3f195e153c6874911819e190432486ad04720a5c5ca808120221944324857b00a6197c2f086410d5a0bf436186b70d8e331448889b3067e0d4440d86cc998b34fc662856b1a3542d632486410b4e1884859c3c50d5542a60668080a14b029414140a9815233ea5cac6490c821aac09c86ac81532e54320864901521ab42d386af19d6429485490b3092a2c32859d0af094142c680583f6a15f173c69c850d07f142b627d8b0ca1571cdc42d875aa15318741a78cd8974f13445d350a58c82)) (q (ReplayFast.packedGroup 6 0x1dd442e516d8c6e20ca8b5c103010141a62129068a2d3174c14151678852109c5c1516580ea10828b1c2bf05e94436197910ca2c30ad4188515f83f245762fa8564a2b7198484d902b1f4945662fb83390dc9455e212843ca2ab19ec24286ed1faa141a8a9c2bf0cb945461298324a29f415443a86ec86430cc4190514d83da09fa89ec4272279452e09a8080a2731a0489c51438cc219ec24291430a0d452632e914786ca0e02342c6850ded3efe7df84a50b5e16d436690330dd14516334884ca27b198442d8fbf094a21bc89e5143902e20543908fad22831b342d686e8a27f3eb4252913d8b6a1ba289dc5830d5544e62cb8578a26f41542535135a0661b32899c1d303f544c63f78866a25f1b348458310a25b178c2428665084a44ae1bb9129887a0f94893c7d90fd944961dd83c90af1448e26486dca243200c252452f899214ba88fc6ab0cde0c2288ec3790f66018a88dc5f30ce21b7288cc3bb077a1aaa2aec5a30ab9445e425886ea22b094c14a5113a0aa1efa87bc5f321ed44461bb8ffaa21f08f42d5510d849a0c92885c32b0649442611c8308a20f1cac3c48206a20b0a4414982510425440e10e872ca2030adc1884f339e663c4a7e9c5e31fa53fee7fd8fa4a1ff21bc4018fa4a1fb17a4366485b90061c8442d50fb86ee12142128665087943e608587590e3943de3388fdaa1eb0cc4879c4c90dc143c62e386dca1df0f3441e50d78aa242f621e90a38fde209a84dc5e70d9942262f39089212740ac3665089885241e61e684a489c3138437b50598466080a818c66b0d59401e11d85aa9ff710f43f588049fa70ddc2a84fc18cfe1bda7d5c361073d3ea682a84a49f4b0f347da4d318cce34c2760c6bb2179028601b80a099d71ae46754caf8d7a40c24b0c6b920b121b635c8fd2888b199c2224861854e435a35ac0210d69202635f880890b71ae47fd48598d8a3e9242bc6b91f8115762a1855c90ab1b1c7d445718a7a15c2429c64d1d81214602490a28adf14f42b7484f847232ba424c6bb12c1211601d909290871afc84d483d8d7a422241ac6b91f5520c609683089043031c80343138d7e0c4a2a8c53b0aa103e601c80f883d300ec0f441e5807607921bdc03d06f50de601e837886fb00f41be409d806e027204fc037013d042e024810a8213012408440fd807203f2055c047015502be02380ae8413012c10442078096081a07fc03901fd082e025820a81f700e407d438f809a0e3a1c6c04d07190e4602683908ddb1aec37647d590c21f5240ec86110411dd643687748e6721b4399473190da1cc200bc83d002d1f1641e87c48eff20f43bf473b907a1cea3a3c83d0e8d1f9641e87e48f9b20f43e6471b90aa1c6a3e5c85510611f0e42a87c28f0f21543c3475d90aa1d723a8c8550ea11ef642a87ca8f3f1ef43cf47938f7a1e4a1afc81d06bd1fd640e87f48fdf20743f747db903a1f6a419c84520f1208e4228842839b215c0e6479b90ae1e6a3f5c8570fd51f1e42b88228f671ecc3e348138f6620d23ffc7b30ffd1f9e3d987e68fa31ecc3e8480d902620ca3cbc8130f2d1e2640987888f03204c3c0471990b61c623b2c85b0ec91c5642c87148f832164406478390b21e0a31ec8530c791efe428863c8eef213c31e4775909218f21afc7c106bd1cce3df835e839b1ddc0e647318eea0732031c73300c51cae39880628e531cac031471d8e52018a00bc71d002d1c7e38f80168e371c6c00b47198e32005a876c3770bc619941f58099050a076c2aa430f8d7e0c3a188c6bf06210c5635f83148da31ae436846f18d761bc2254c6bd095112b635e84ac894b1af425244a78d7a129a255c6bd0955154e29d85528aab14ec2aa50858be24212412c6c3104902a636080a89f7b1b1c7de50978d8e425a84cc249213141d63619074a04f010481350498d8a4122072c6c501c9407e363901ea03308ac80c501b8462406a109c05104250e7e029839e8df31b0c37c46fb8d861bea37bc6c30ded1bf636186fc83fb010c0fe44bf8d8a12fa25ec6c509790c9e363832689871b1426144bb8d8a12ea260c6c509811b8636086e083b315240ec436b8a8e0daa2c0c5450b0104460278110814f00fc0534105808204122afc5430abd158e2a185628aff15142bf457d8a8a15f22bdc5450af515e62a2857883f7010c0fd42038086080a0ffc04303fd08060218200870301141c04387808a0e1a1c2c04507090c7e363831e86471b1c19143258d8e0c927e6c6b91f9915962a185648dcb1b0437246e38d821b8a36fc6c10dbd1b7636086dca16b1ae485a4fb380863eca089c5ed022524062f88900a1031b148404383808a0e0a7d8c0451f611c5638a8016a1d7018c07c874f0e550d9e1cf854706ce1972874c65d01e24382873c5cd04b2095c32e90e5886210cc01a50e39d0a3d1c2818f4ea1c317348704941824200f44a050e18b96025c82550df9d0a437678d834f1df1436e0c78189011e029a2b8c5ff0ae1435e12480c9051e3ffc14050d58c86192c35550d38cda150c2af86ad046a3ff2868c66d0b421aaa85bc5e503c6098285ac6bd0d762f72846c6830a8a166484650ad80a611e2842c2b1214d3cce799834f1d3d15763368fd70ab9415e341847b0c8a1aba817ce8b0a9e39c235ac02d07b2434a359c6b30c7e1ad2816c3d9012d) (ReplayFast.packedGroup 6 0x1344592437d9646134c59740078092001c6cf40fd99fe1232074c1d50591015e17d929300ab17d47ed400781d201346e680071f62372a003d28f1b3222bc0268dcd0aee11a46ea84711bbe111c074804b1b5e10ec43d8007113e01541be854b05f636b42a782d11bc21a7c6dc4055809e13fc27e8dab1ba204ac0668081202208ac6dc82d11b59001e21d8ddf088e001c02a8057059619cc07e87570ffe123427d84ff1bb636ac26581631f714a3e074866f204d371e1b08384915f01346e6857708d237542388ddf088e03a40258daf072e0ef41dc83b71ffe37846e88dcb1b5a13f42a7837d087636646ed902702ea19d429b898a86fb002402a8057091a0df43e287fc8aef03a40258daf009a373480d8de10aee37546e3807d00fe044401780df115e084a6e3c5771baa01346e6804b1b5e406c6f08dc7253604426e3c0e9009a3734018802f01be0e7c457cd99009a373431f866f1f6219b49478dcb1b5a10ec2a789508aef01346e6804b1b5e406c6f080e9025e044406f866f1f621a843368d991b9636e417d8dad05a2153c45740e9809636bc0268dcd186a30cc074812f08d20eec0888031248215dc1cf40e9a53236ac0258daf009a373494a804b1b5e01346e68c351866371c018802f01d2084c950807f073d371e095804b1b5e01346e68c3518660444950819703aa371c109822d045e36d41a48db8a53f0f5c1fc5299809a373461a8c33253e4a8494c804d1b9a012c94a8daea54311bc23a865ca53f012c6d7929f009a37340ea929504254a7e116822f253b36d41a78db8a533012c6d7804d1b9a406c94c929b825a1aca94cc111203600bc3599297845e084a94ac5750aee1aaa813c129204d4a4e0e781faa52308b411d857ea51f07fc17d82370af50c7e1628257063d4a362b282371fb51a5e34086970cb94a2e347869b0cb94a2630b85d4a50f013c0d7528582b641440ad9285064d414632d9050a50b174c12b825910b14a0e1bb8550a50308d4101527f8b32188293ec7470ed149ee33d84291f7d12e632d84af09723e9c1935279a05612aa93bd0fd208a4132828c4c307ba414293ac39d0d1211da4a5c67b12954196832815b0ba60c9a3cac5850bf64132151c227017a027415190b90f2949ce81e85b7061d49c614f8260a09b177c826526f8b760c34425526d87ca0ffc310526b90661dda934d14707020d8423b5267910a201a2a8c55107ca49963ed88269faf0e241e18fd6a4c708dc101526187860e2292fc5fd067e47b292ec5970d61496e82a88670da11b4e3698350a4b31f6c4235257853e0d4292ac243061d494e2c182970c11494632782f2a49f07e42fa827e903b2074420524d8586040417a524b8c9a1ac2924c56b1f3d45c62fa9170a3071b1c8c152478b521dcc04040eb81d203ac348c69d0d221972922c2d103c9490e088924181d603a432e523f871a48f63e8874aa46748cc38e523b8876035407e5239a2ee16aa3a0c0c30e82103291bc2c504ae0c9291ac5f50abd1e2e2b5820907221f443c552338eb20422918c037017e1c72917c2e9020948b633a85648f2f1cac3cb82a2a457140c7cc473f86f21ecc39f511f878e0f1403f807d223d48a60678420a44f01fc03d84a0802304240088206a3df387406b91ee9f4318147d050478bb6411a912c3a90e59488e2ed92218cc61b3290fc5c70ba609fa90ec5f7243719cc3725219844200ec024811920f9485e228810aa42b118c25040ed81da1972909c0d501f548460e981fea41f146c250520d8cda157a905c7bd24131d1405552078efa481639c809ca40715641c2520181ae03ea8ffc74f01f547f606a80fb0e9a1d6442847818f061de23aac7810ea947ee0e38208a3f30d847d58597070947c604191f0a3ef42e43a151b581f246d408551f5810602aa8f8c0ab23e21d0a8f9c0d9028a042c3ae8766a3e342e404f51ef810a02740a287630e691bae7d68ff10dd51ed63db87b51f8e3eb437551ed8d7e18c441987ad10e61baa318c6310c7247ae81e91e99f920c3a8e4c3d709de130a7f5d0e5239211dc0878feaa3cf08cc0ff5047a08e1b328f2c23503f9478e08b91e1a39e03648efc7450eba042a83fc04520fd47762ac8388a3b710e432e51d9885210945c551d789a613545e251d58c6a0c3a8e9c0d90211474605b80b51ce9473e04580aaa39b030c05c8da49bf300e401e803b1bf1472e395880d0b254726872847aa38f19e482f88290add4716327865b08f53eae1db8faaa387071c0f251c184e207f28dfc66314e92e9e5de8ba7175d46f632f86ca9fab41ac7ea8508a37740cc36851b9884a10fa8dbc0f9236b1d3c3ad518584a646128d9c22320f946c633090fca35f178c8c351ad84a60c9a8d5c3cd07d5469e83e91a6a3532a0c5f081e31439469e3fe848ea34b19ac35551a38bce1b428d0c6330b6a12928cfc87510ce3f2a8cec5f70dbd44ee241913aa3371a241ce8578a333078c3338552a32f1a0c35546978d2e15e28cac6610d9d464e33586aea3230924141518f84920a428c6c2490ba9462e0f182d2a313109c253518786ee15528a8c32b057e45428c2c32b203d460e15f90e7203d460618e865ca2ff41842ea517d8d9a40cc376517ba1ce0c928bcc6751fb516e62dc84a4a2ef1a042c051758bce424a8b9c2bf064945c60fc855ea2df))) (q (q (ReplayFast.packedGroup 6 0x8e484f5363846609c41595361846607ea9afc46b022115fe344857ea2f307ec8bc81fca6bb13d423c535b8d0215e29acc38d001e02aa9abc62526ab171c1fc51dd892a11e27ddc3c323b915662ac81fe8f8700f43e1872d00120de2206c0b3010614040558fbb08194d4e2e983fc8e2f1dac00587168aaf155c1c453518d0612029a7c0c9014d3fde11d8ff6a69b0334210534b858200d21b0c36123c54d262f383cd07c942a609590a8a68f1c1437b51538d8e454a9a2c3470df1054616082c320c1053e0a8814f20954d0e14f90fd208b411430553418c8a1934357485388f21a0c4298476a623473c06c9310a67f14f42fd8836a67b19ac370489f8be6227a99dc5c90dc94ce643b906aa66f07bc0ec5335910a1552999c24f012d4bc60a287630e99484e08a92128fc31f8497853318eae1ffc249532fa1721f8a904c72d241103be2bd839e81db03bc076532d810602cc04f426b84d61752995c35b26054ca60e38206a64f00f41d5907ca64b0eec0405323a12a41e2990c6950d42038a810d021013d4c7e83e87fd09214c763e48390a63741f43b881b6a6331a643469240a62f0f041c05315810a02fc40092f2850f48943a291ce84fb09f42e48286a627020c02e90b90e9e027c1b980faa6233f6408451ff891e47fc3fc530f87860e02986c3c307094c2e1de839ea61307ec02a81fea60f0d841db8380a60b0f0425052f3817e0f8c04f47e3810a027a3f0c7e30fc21ef485c92f326070e941c650b1822e42c40855301847a020297fc22f06114bf62e383fca5f702cc1f191f0a5f3020c05980aaa5ef16842f68622904b1c1441252f5846e402a979c00f013d4896026922485d7006c011808080330064010808085b70bac16d865ca5e30e94206500d878e148480642ed85b607fa16ec10505ba0bb432e5201823a4802049c09101261752977c3c5025e119425052038786480a949c22b25251cbe01c872ea43b00e409083b10e5d0e3e1ad856b071d41d61e2852708411bae19f82430dd513ce2799074866b0cd490e436586ca0e1a975c0c90126029a973c0d705a203e2971c04b075215ac395878904114b6e08b80d9216204227fac0791fe907a610b81c703d14abe11e82350abd47f608a91fc80071f3483e80030719408e0db902301f53fde0678ff6a3c70efc1c051c399920d3c66d4c0d981a140c6074c7188a22e5605a91e2917b31cc2818c709163173497541e7a5ce17dc32183390dbe1c2c38685cd25c21b942a18547070e4b8c0f3828523ce22f40b481010b96173404b88b1209528be2e58b94917b06c40c288b10eff051c3bf48b18b9601ac029806508420fda450c04f01ce1dfe0a4904a83cf150c2a3838725c6173497086570cb2190c12d816d014605fc13882f903ce4bbc450904b0efe03c2450c5430a8e0e1c03588a1116222f4455889d25b64aba3bfcc41023a013c82580d301f21d4c3bf8a2f110632d48e18c9c945f190c32c82f90a86151480383c70a86151c1c38a33145e28dc51692af14614bbe2e685450a92405680a821283cf09c42a285491a1e08e4352821304e2096c321865905f2192c0f392db00fa01fc1e283090d614b8e2e692e10c96195c32c85430a92190c141827f02da028c0bf92e322e24ac40ff8fb30d6201fc03d904b09424bb608780f0985302d461452e38cb2190c17a82fd0d4a4b8a973d2e70bee0ce432186e50dbe4bb416585cd0cb2150c2a2854702c605e40ba8387050a4b2c17a86a50d4e3ffc67b8c6d188233b46048cb519e60ebc06b804b043a048407c875320fa02cc61152ed8b9a05e4975c28523ce0a0a974cc370242322a973c33919054b9608a80d502114b564118806a5a3153c64e4d23a5a2342c1d58d2291074b544418caa83cf4b2c67b8c9d188233b465a8cf125aa4b4408e854f0096071c06181e6988f049408e8c46a5c74b2c2a2854919ee332466d8c6d188233b411380c1046a45c408e80d7075e0b2c07c875320fa012c1098cb4a5c3010c01f8284a5bf02ec96ec0850139479e2a1854923cd4b6e2909118a5b333c42818cf2a5af0ddc67652d58446087464b52d3807a00ec65052d187660ebc68147a9838e1ea2967c729259b1d3c07f52cb807200f462152c985d245c2952c04b008e307a695c6050f2d33066958cd504323302695c227043a32c2690c3bb2549323e6908c8b191e13f46444d219a56347427f8d209a57140c2808d2a988b311c2818c44a58f1d7c08552c58c3a443a961c0d712814b0668f860519a54afe05d8085013a408681081b6a2e3150c2a4917099c33fc43cc4c0799c233741f18c06a57b153c64252bb822e042a95cc04d0092316a95bc12d256b192c32b847d07e611ea959cc8d1a3e140c69452b18a86152411b81fea1af178c1bb90d6a55f10141bb8d02a55b343421d8d2ea557321421d8c8aa553133c21484a6a54f203439552a58a8a151c231839ea54734bc69285031925339e6558c4b05a2339a950c5430a8a2e645d08585173d4a6e2a1854500d601a42d552999936153c66e528f991a33941a78cd2a233032421050b38c96190c1e390b282b3192c321911882af05640ab904aa2e308d40ff4d15992633a41a78cd698c33454695845118c13ee611e830899ff150c2a2807d00f616aa457c7010ded227e33886e490f719d48b8457789aa) (ReplayFast.packedGroup 6 0x44462139110803f1c4400f516b82620412829c15322a123d60608227263523c614b8624908b172c32e4811876a4c7a00fc01f0e0e2c02407c6830cde0afc873910a8f4b0b04829401fa702007a3bec0f3030d007e3838abb037a4f2433085db0d9a21748368707280604f400f833d2519007e38387a5279219842ed86cd10ba3fc4a02906d2806218c3f588650fb21ae427d8639003e4fdc47888f515ca28ec2138fa5028204fc15b884d061e09143be8af70cda203c26b9401089a2bf421e859706da3f6c2fa89dc901f203c408871b0e760dbc1f583e5081202723bec4270cc2176c36688690e4a218c3f588650fb20ddc9f983eb087a4afc1aa401f8e0e1e949e486610bb61b3442e940510ca1e4435c801f15ca277412193cd24e24cfc57b81db22722bf2123c5972335007e16587a5279219842ed86cd0e0e501443287d9110a1ae412d801f15ca2bdc12393cc803f4ecc00f802722d5091e12391871fa60ddc2c6884507d60f943be84092409501e9a5865ca57f049495f5405879a2b92a01d3a715c9500633086b927ff10949dc46398b7618e418753f7a4aa28ea39ec3030e7a027a9e7c7150e691e963d2938189b64fda3d2d3810e0e1e9459b5073889a21323d2d3c90cc2176c366885d20da4e04839833d0e0e06f49e787a4a7034e0483953fd9df63b921bdc54f06f54fee24f849502214fe63369250a4971914925510b857e442a9f6c3b30e5941ce271870727da41cc59b93f7898a4fd60a683d7097d41ce9f6870715ca0d0483953f38fb222143308fd306ee18149a447a5a74e2c4a39ec7a50e794fc61d6931ea7df288c2c28a26a7db4fb43838abaa7db4f2433085db0d9a21a4392885d20da1c1c9d3813d27da0d540d8939315514fb6554829720694fae1298322a7a70ddc9e953e98c8e193c35853c78a62062424193c6a7cf0d441aa83b30452030c091931aa7cb01440298580a7c7174c14053c58eca050a92bc3cd07d13bee9e28efa903743f440d9256a7c302ac861d0c3036d408604280bb20414f7e1a4834f1d0d46de8db8108a7bb035c07c53db807200f422147df89ae1f043ef53d982460ecc3a053b98a7a4ee238fc7890e3d24ae018803312554f5e1ff83e4a7ab09541288034a147428c2aa53d3888646ac079809903094f462c28ef6a79f04f494653cd86ee199429d83cd0bba22143ec88331fa6180c1f2516b84920ccc8b553cb87ba0f6c9a5803503da0bca8b5c87b03f2493c35285a30b4a0a9c8b582f0a7931c343838b02a78f03cc21f53c5869639da9e1c43b1d29499693291aaa7831f0426b47bf887a1fbc3df53bf829a136c25e53bd885e19729ddc4ab0b7e0c4a84ad095274d1b4e3699254a77319f442640e181c204129dbc121263d4ed6051818a86c7150c2fa915f06c64eca916c043007e09f21efc3df0c15157e916930f0abd4ece8af930f10f52dd62ee85d916e94ec61a09184a75f031c05353ad83da0a129d5c16505d209f28d6c34323594e8e332837727464e9e21393a686470d0419153a98d0611ea876c8850fb243b29d3c3cd095547de04e91f725f14e963ba881ea747499c2aa436386c6175299dd33b06494e862cb939f8d0215ea9cec18f018e436a9cdc1f100694e16928938507014e661b18380a03f0d0480f51398cda165c89c9397a60e158a9cac14b037a4e4e1a0928ca72304cc082538f8b0a2ff29c6c5d90b0a1e5440e9198a71708ec1595389884e12aa9c3c04f035910e606782b286d30da421c5071a0e2174c25f5385a4a201fc1e181fb0abd4e0e0a5832284c7177c1315381867a052c0de928ca6ff076c2b1528d89c606aa928c565251a07ea833c25320cd44864a5842909aa4484437514d8c7e4942897c24b2299407e129901e8c6b26ec42e8ff11f5a197c2f0912f062618d42db903ca6fb178432f8552a0a7196c161905309854dee9bd8ff3097a12fc21b83dd00694dee21a83db09754de60a582bf22194dde91b910d03f94dd62ec93750e4e49529bac1e3048649c29b4c85d0b6e4da29b9c24926e317c42ea5363829a130a3c9c79310d144d635985290c51433e89a903c883b10748675255856e4952923c5a7248d3fae27a8feaa2f71b1c8bd4ec18a7a3b027dbc6bb1f6d4c4e08e93128fc302fc3f051ff824247fa971c21d25c50b7609882dc8d2f151434b4003809a000a811c11d20451e2e1d4878aa2ab134c8aa50e78d8e439a1b3c05306cd32be1e68caea2af19848ab53438bb64d0a858c0d9216149be08b81b686fb15dc1be45bd8b7a49ba318c5b30c613fee2138ffaa223199488850a9809e42a2973c11f25cd491605c91cea47702e4055438f875e0e3a90bc11b242d47c605991f0a3f3046c91d4733844249122a0c3c323f114fe29f8732839b15040e647318a821cc21afc53f06bd4d7e0639362a5df04bc9af4559846e15622abc3c70aad0bb611a82eca45f145497748b18b8622c28e8c131245d470611991c0a39b02e48e84dc7818a47322b8c6790ae1214608a88508adf19e42b7482184722082003c047000d0ede1db8dc6a6df0f041c1515f8cea457a054c5c50151406602190189f6f14f47db905ea6970b0c9a550d38b42434a9b6c3390dc54d1e33f9346a6d706ec0dc8080a6d33fc41875367a60e15e284ad09506294d967f686f0a3d716b42d891eaa13f)) (q (ReplayFast.packedGroup 6 0x1e9aa87c5ef287d543682a88751016423ca79550b846e07f212bc2c504ae0c9aa84c5ef0dbd541e25484a70b6a18cc378550584be30027dfc42909aa19ec7df5503811e00d28dec5e123794ef636293bcaa0318ec319862d28bf0cfc9b4d1eb28be4da436654ff8cde010c02082f6a9fb052c88554fb87ba157a3d4c04b0f51533e06b94cea9f30d3c28554f7a9ee3f4a8abc37720b644c48ab54f7989e416a89fd06d227d53d6376833d230953ce19f91d4a9e3041c0d454efa06641aa8dcc485237109762df825ca33f41548cf51d5a0d61bb42db91d4a9db174c14a54eb89e2461a384c9bb10c61fac43287d9084e0ddc8ad934909fa10f2270c70909c1539621294e48e7b02ec0d9873ca9d3109c1bb8442a9cf138c1fd54e5890a10f2a71c41723314a9e1e684270bc60ddc35d853b29923e948888807100a22143ec88330fd63f4c1f583e50bfe110c11183b3017e0484953526586ee49948d754e188120fb405e860a8c6b0cfc31a54df8bb20ddc1e68fa5080a1702a0ec67b283953762fe906a90bf217c7ee54db8b0a5202272c4e5230d4f4e21393d2a9b319149df54d787ae130aa6ac5db0da9534e9d3902b20b5534630885d48ae70134025857291e30ffc47854cf836a03e43a687530ec641f40028144982f305c3a65365867e40f48199194909313549b28848a99b410c81e425d84ba0faa953d2a70b21532e0f18f1120b23b3aa64cfa524ce46baa63c3f5298b0eec1cf54c38d061ac2848c5ed0b424bdc868855d0c42424435650a58be24292a60c0cb05654c061e39300a9131c34a4454bf8bfa4482a5ec3d707f91bde27c867f0dfe1bdaa5dc4f91f8152e6269867b20f552de06d82b907a30f441e98016a96b05348e454b389f20d1c37e54b188aa3e12a57c4d1227952ae27a81bd295552b6268904ea957105c38884950a6d52a609b808107760f141fd54a783b640daa52c39307f5528e8cd8a9a8dfb19fc37e47a9842e1ea2008c75d0f0e0042a50c66b0db9527e1978322a93b3a3474b843b1be93c861a68f20a937031c15954999fa60ddc93251138d7a43bc2149112a823054c2639410802f005c3b481428647094c0a58322a92f218c3665495a6fa313c4dd5493875a0ec49a454918b0640daa47c0d50e5d52361e68832a90740dc949857a86f70ebc1bd50778d8a41da93dc4d124f54efe26293bea35f19948d745738cf215ca7e9c6651fa52dd62ed8b74a33313bc94f48558bca4662176c1d305d9054e263833102a60c94323948310a9245e2f2919903c6245aa45c11d0e5d12f6264814d09b612f29b6c5f726d9521e19b9486a913132488d5487899219ca893d12707d5116e026804908b55216213842517594e6e2f9939a8e4f1c9c18754838b8e1b92a40c5fb0c0d51fe04591f2a8fb0db42c190f6a36b04548da547b829a069a8dac0d5236951e62728fc0a1e31a24878547785520a3a371c4c90dc551d65c484d1172151ce2638fd0a8e3066c14a47fb8be21feaa37c63720f151b620285dd0c15494e2fe8606a49f043409d482f90f6494c92746e18ef620ba339c6730dc151ae27a9274a31b1b048c65469882e138c29a50ffa1fe1bc2a33c04f034d51969d783d907f1518e1da872c895b423c43b87af20aa10a426a86f10b6a12b2a30c5d3051d515626890789513446c36e85ef151143c61ce84808b370f8c81044bd897a12fc32290f0872f166c34483970af14f1e81381a68f7f14ec1bb87be8ceb4f1c0c583ff28a904a609481108abf19d42af545fa3d6433aa2ecbdf06ee2daa8b7c02322dd516e2f88622a8b305fc13e54578bb61b328b7c06702090e6629d916f13750dae1cc836aa8ab02641f44ba5884e10945d2545380ee4412a28c14d285d513e0a68fcea89b092492751b1848646c4845830ea707094c1989382a0cb056c275905120c9460e339832d2305512e2fe894a8b731af437488710b7221baa24c8fb216d338615b824303c60c5467082d6a4370cdc90d54478bbe17744f85445909a2014252544387f2174c148526b8d7614f42ff926aa8833fc440f543f8ce60cdc36f543d882a0202a1dc4ef035515ce2ff8572a87302dc8e75437816a06daa1ac33f1f8950ce26383348d0f1a1c32e54318dd61e32a17c3d709de12fa072c4eb01c9157e9cd855e897712ec0b784c2a85b010c02082f8a8573fc492a54298bfe3eda9b3d0ff0dd9413e8278fa48b2b1654936d3671fb522be2f18377079a17bc45784cd1f4a201c44287d924da3f4aa13d26107120efc310526d8b0649b2a12d0551f49508e7108f9708763de2a10c15b20cd16e642688030b7116ee35d85baa83f177c81d46398d7e3f1c31c541d89aa44f28a7c4d5229e2122a06d081281a1302939c5fd0bb6433a31ec2b5061d18c63d586308b7716ec31e884d211e18c643892728b7716ec318541ba17e02b2a0ccf4f1e7610ec7075417877a11e2a0ace9d1e5e0d3c7885413816a4b6a9eac47b08f2194c32b84330862014c9ea541182a63e9a425c6f5064d18e631c884aa81f1a1c27b8344a81b10d421b93d5a7aa1752a05c3bf071150261bb8b38a80b069437a81a6a36f035408a91b6a80713e437e518d8bee079c8c6540187820e229fbc3ff07f54fce33885f30ac94e6e02280430ac9157e9cd855ea793160c8cd52058d0e13dc8c3c3470df9) (q (ReplayFast.packedGroup 6 0x554467c49a98b86190c4d48c9118ee4adc950954f0d4e1c4c0f386e527de0a7cac78ced0a8605d464e8cc91906153c95592d917c94ade63b90c98f5233da63bc9a90f52432436d816f03021c4c35384fb2a9e342c6968c772586312a864c9a90f524324389954f1a6943263d48d3513520cdc353854303ce1514aa08c9127de0a7c864938d2b2a334c955c23908714326410817d2af541fe9558c36992326a43d4854319221c4c0f3907f1956565caae507f8a862fe4aab89a919221c4c950854317f21b6c96b4c91aab626a2517cd3d1a1a153c65649a9935215142a4823904261ea42e585431a7a34346568cc30a9e43545fa856b1a324adc69083f894474af464849a98f52192c2e685430b86151469e8d0d195a335c2a789a917f2181414f90d51a4a288c09c911f10c243223d4c5430a8a08f435486a52b2628bc94d8cff221e55c483f83c706121ea4ad182e92b421964321817f200214e2ad0c5cd0b860a141598d251a1a3054abb83e313ed563e6798ced087631023d4c23d145e33fc18485430a8a443c1e3929b2ae241fc35286a905ce1ea4410958e8f5328bc94d9571047a33fc83f830905ce0b9416586a50a86151488783c707421aa42a48213195a56846928cd7259603146978cc3189a048414f87a8aaf755ec66855a1945e4a6cab8823d19fe41fc35486a5255a2e82acfcc4d258631e2634d2c318d155765fc955d152556162e686592b0928beacf92c5145e5684ad1c5430d4a1aa42a3930d255a2b2aad0d59f0b4e08f4156901cab3f08f42e685450a925676109828eab27564c577559b852e0a3a962c5430a8a4b12ac9c5450a9208f410995932b314b161e392c4ab33173414a55938a8a152411e82130b9a564cacc861d051d566635286a90b964a8c0cd83f8ab271a9435485450a9208f4109864b0b9617342a1910f223e4a8ca3883f899b31a9411e864b0a861514321910f19b2564aa20c85528824952acbc33719ed56566088d1f07c6341a66ac5430a92557a609c5c30c4a33542a1854900ee03240fe8c12ab27170c31286a50c4d56466048ced07c633c2ac7cd25182a3434ac792ada55a3132ac7c3e316a956366008c7f04be31ea635cc6918d60d3c6335505869e541463d5247819a491a97accd31952097c6084cdf8442089464c4ccd8a864bd42a18fcd10ba32747f881e324aa2d12659c64b0c861ac430c86ae996332cc1a78ccd0ad632c2659ccb30ad6337aac5cc990a9e332aac4c5450a8e11a41cf5587992e153c65b52b78a8626ac4d480cf0472192c32c86510a8a190c1dc909d213e4adc1b34945928a26eaac2c14f0649560e0b98181251d4af695e8c7a82e305c40ae90e0ab034b6464152f5a5ea3272abfc67d222555ae0c1956aa71f4e3c5fd4c139956097c60952f597f6078c5155239846e4bd41e49238a10315242a39080a247170c321912285a70adc169557d856e1dd29c6c5430a8a2dec5bb938d14b155ee61e843b199555e620291f0aaef32b466b825f182955d632586570cb219443218197032643a2ab9c5cb07ed55c62a185452adf01e403b85aaaadb1014510556b82ee4a3a5d1c01f174542067f99080a7df150c2a293eeaad3133c5ea55678c0a335aab2c6ad0d6212543895563a386320aab0c5430a9209bcaafc23303f94b069608d34aabb078c514472784860adc1a7834b0e4e42daaadc01f17414b5e96b8b7caab30adc333824303c642dc7b582d2aaaf32a42a78d06870f150c2a38386aaab4934051904aaaa70f242d555518e26553e00f92a0aa9b150c2a28077083616aaaa5c01f0e25469624a91a4aa93172431155479d3a3e3c2808f9caa8b3a747cb85031f1d54e6a9c8f10aa8329945cf8a0517424e345cc55399ece0d3474e54b18bea165c906492185ce0c2248dc5a70b520202481c9032a822434a9c80530e1a19ac1fd851b25fa1b72481c91b2a822434a9c805311fe551449083fb0a4e146c7ce9541121a54e402983fb0a52146c293804f2962241c26a8ddb1c9e3a745ca94d3120552c6029804f1fa22414a588e4eaa8b5504486953900a60fec2938fc0aa8354e4aa08921268e13ecaa1c06500a601ac21083faaa8313ec033806b094223fca9c804f0906550448384d12a86205c40a88031f5a41e4841842321e22a8aaa1c05327ee1412aa0d53926a3014c027842f26a154fe02994bcaa7b420c551553b80d6019c250553989c6019c03584f509410fc62e383f10c4154de1dd83c507e954d61fc952107f954ce2cc935aaa6343bc59994b9166d4bd602192f4aa5f54bc26984d5179154be5d884d11751256e0278053090124f64ad8661127a418c4d6552d885e1a0c422552b829a41229f0c08327c154a61a68f36aa4f0fbc2ea532580a64c92a92c5f70dc91efe33287be9c173ce4705843b1e91548e19f9254895b19ec2564fb78bfe090c2f58fb6a7070d049c1477d81321df2414d05f105215c2a90c3b9073d547e31786cca80f19bc36285cb07ba501a422c6c5108a130aa8ec4250cf616ea378c6790de153ee21a84370b8e53ea339c3370ce545162139144aa371514344839d21e219742c0924101d14ede1ec83fca01b02fc9db43ed819240321f3c3ed0b5e0f9aa8cc5e724ad545e82d8c4f235d54564329513910a2152a88c243067e1e9e3d395110c5e47a2a88d03d0c56) (ReplayFast.packedGroup 6 0xea4680839f1243111c42847858742192c32c86510a8a190c68283a7256a2482370d0eb1a0508261048c0b23ea3092104c7430dc233f48838ccb19560e8403991c3047204b4184804f196e012c3c280f3007219642a185492382328480281c7042e2084104891b1a1615ac68083bb07723414681812119621ca28fac74325f132ae8e18239025a013c0408197007e32146128c0b195647d28e1c0c7184a4be460551078b9a566a875c3b11a461aa46824cd58c0a1a946854cb18cb2150c2a48643018602fc6428c0b238240020b8c21d02e2342a3d0c4470a8a151c22784551a0a531468041718d4a343202fc7a100be048c08c8c8518b2013c06f817080bf32c402f821b0096150c2a490eb19aa470412d8c0b006e1ca438e90b90f06081c006809ca1d7012c65092d3038e441a02fc21b1a1a43ac62c805f00ba3094008c0ad00221d12875c5430a8a0e846968c4b1a1534b61d08587075233aeac48d008f430bf43d08ce78cb2190cab082f523cd1e86621811f043632840e382d1040e1e0c3d08302999b03548754cb19956321461280b3193132ae05a8c249933302c648c17719d9312e11d861b0b55308608e80f892cb335412d809c92430d9c68048f18436081a3ddc7bb20bd1dce05a80c1184105c6020817081ff03fc19e85cd0ee6328c148477381fe1b8619e9598888b007c56540ff888a190c2a18af701fe192c357936f1a1a2aec1bb8aca888b151457e854315ee11142c188f1160617844dd886510461b8414b861b0ee62c02370c5cd0b86150c57b88f1160611142c186e113762194442937d03b6248414080ff2ad524862a18af711e22c0c22285830dc226ec432888526fa076c07f86590c86277444788551476560c17b48f18dc211142a18af70a92079c4ee950b111e23c46758c9891e3079c4ee829f0e162c02447c61b12411b86222854315ee03fc32c85490c861b8458181e713ba542c179888e8dc3160c2a28afd0a862bdc32f949503b634b414b861b160216262fd9046888b151457e854315ee312c2c28b010e221c2c577844511e623dcac28b030a862bdc2f0865f0d9a21a439288670e46192c07f86430a8a2bf435884830b0a2c042c488f126de470c1548ca319aa277466686e0888b151457e854315ee312c2c28b010e162c0c3888aef0c9603fc32186b1090623cc47b86570cb219444dd886710d21c8c39288f1088a06c47ff956119624a3c1dd95890302060c0b790e8888b324451d854515fa150c57b8c4b0b0a2c0432580ff0c861ac4241871115de1c2c58189bb10ce1c8c434872511e206c4222861f078a4a3c4b2936f0306277494c95052b1511162a28afd0a862bdc2c28b010c9603fc32186b1090626ec43187eb10ca22142e18625052e251455d8445159523c62e1850b11e20d52648cc4b0c9603fc32186b126de03fc32c864305ee150c6488af69897150c57b8ce71606079c4ee8cf7189632ac675c1e3066e28ea625d5611895339e2a18af719ee26ec432888526fa076c950854315ee03fc32c864319ce33ac51d4d2d8a862bdc07f85cd0cb2170c3218d2ca193170c92386269a5b09fc17989dd111f223c51d4ca38a8a1524116821298ef31dc02885cd06820a5263bc659256d312e2e685451ffe0a3a61cd515137525962e685430b86151c1408183070a555a490d571271520b62a285490462084a3b9c5fb0c11164632c94ff0c865552175c07d00fe0c2207fc38705d603fc172917081ff150c07f8af68b0f0ebc1da8d0481ff1dcc4b288132b0e0bac63b87a90b0e312c2b583a901fe18042c847a9826224822c8c5451026561c3d48883173e1a9c2c88c39105a32843c191fa98ef2594409958718ee312c2b5854515f932460c0955698ef170c3d480ff04721894311807f12ca204cac382eb0a8a151c3538587073e0b9c81392b4902715142a492968b0f03fc17587730d4e4b2c4b286010a8a012c10e8587173e30e400f8c431a0a2fac1da81212aae1644409817b00c606d495e458781fe1dcc38887730cae0bac353896518ee161c10e85cb1922128c25d955702de05ec95e8ca300fa01fc1dc830905962bbc62392cb117a533c6224ca38a8a151c273839e9923132caab4c4b9a02153c651477385d61ea42e180ff0c46558431080cf0472192c88f854321aa04e4517909c85d70bac96487728dc333b464e8cb5075e153c0f486e10b251dce4b2854319da32742a78af685d70bac4b287732b1e312a61cc54f194e10ec61c4c4b8a862e649688cec8ee703fc2a18549046a07f415485c30f5203fc31285490a8608d40fe85cd050603248b8830700861dcc175958e8ee7259ca1e42eb8d4e04e44b280ff0f52192c2e185450a92151c32186210c461b7c88f8239019e084c17580190ee600d499289b3198615ac68c49658f5234f435387a91a1634b4648896500fa43244908c4b08762b2a95bc14f20cd4a860c08d34992308bc11c8c138b9a0a3a4b2c0ff0a8a152410989650b9a51da4b2c7a912ca04c44908cf692cb1ea42a4854303fa32ac6968d0b01fe312c21d8b9912ce259450281e314ca0c1c04082ad182531de38580fe9353192c3218ffc81ff15242a189a9046a07f40f3917105960ba43d48c771a16312c69e87130d4e13ec69683ad024210ec99880fe98ef15242a189a9046a07f40f3917105ca))))) (q (q (q (ReplayFast.packedGroup 6 0x24f44d6833d126215c28aec5fd2099342602180451a11313e7e68c4f1f85441e33292a6a113197c84449b5808a269408989b498c3012463050eb89aa422286bc3cd2241431e02490f8a16318cc83d501da3362be2805c53b218d34f62ed86d091e752cc4794d2d82de3f3a695ce8b278637ca686c2d90dbd342e14f8eac82a7094c0a94d098cda4572683d02f1d3534169a982949a07237c64acc1d11d90ca61948c9499470f2c8c64c31810602cc8fb4c2f8cca435a615c70b294130a6a24885498470ddc7e14c1f8bb61b2a60ec6712735306e3d8925497ff0ce45ff4c198e1a46925ffc2490bee4b823aac05129d915d611883bd0aea16aa0aac155058e419a399c7330eaa4b9a5c7c5832a251f3e2f192828ee7017c1b692ac871f0e3c02d87730f9e060c64147cf80b632323b9c38f02f205dc67a438f871e02cc3b98c2302f630b23b9c38f0166016c60d438f9822016c600817b1811016e05d80b517fe30a42a487730a86470405a8c1d171e02d461380b50ee6316c61880b500be1dcc02d8ca3183e0e3c2b587cf0f1247ea5c7c773016a192c32b820907720fcc6168b8f08f6146c88c861f18652e3e05a877300be316c61885490a86470460e854f07720fcc6168c2f2b1230ac27f8c2b00be2e3c21d817f18312e3e2a18b8f0a42435262dc3c718b534061ad838c99fb0e9483e4ced875241f2675c5430a9233048e0888299bb4cbc3944cd5902632aa397c0d70e5d332e2a18545196616aa65bc34f19c53176092811718b932ae026804b197132860918ce29933430c8e74c29818630a2625c5430a8a312a648c23d2039321617792b098df192c32186b098c30454a4747498f121d2262dc5430a8a18748034387884a110a02fc38700bd316669e95671a49310e6308c430896113c62d4c439a22115462e4c25809e039c17a4c0b877656223b0c10b0ec21ffc24847a1817642c23cbc64b0cae013c029847c8f0b0f1425046e18c3e48a202fc05f1a0d08262a285472a41017e02f8c43030233b20b8d0b925b9017e02f817119ba03cc11282211996339c650405f80be05c466e811f0412316406a878518161e5c07c87a10dc11e5e0b88cdd0a86152416582d1194233b413c82008f0b082462c80d50092017c681817119ba047c07980390a86152405f86e101f20b2c1688ca119ce4ac41008ccb1a16348c64246e181aa0124681817119ba047c01c85450a8e1d343a9875920fa0e841d28d01073e111c085420982e233743cb87530412328497386e118dd0bd62a48547007e540a104c05f1a0608243c2817119ba047c61287970ea603cc32c864319220b2c17a80f901ae43ac6374c9182e203cc6738ccb008e337408f80390a86152495882011a16321612d8d2a8f2f017c3d0803900be340c3c2817119ba047c83e804718491e161d083b1074a33ac682405f82e2337408f80f30cb2190c3cb8c6f01ae017c16582f701f2339c3a68ccb217e50e4612405f984a017c642879718de035c0b88cdd023e1e1407c874d217e26a605a91ce80bf05c466e89a900be328c65b49a9935232843cb8c6f01ae05c466e811f0f0a03e43a9873b19963244605825f12c926a63cb8c6f01ae05c466e811f0f0a03e43a9873b01e6150c2a48ce70402332c12d8965181609e46764965810a02f404e47858f2e31bc0b88cdd0f0a047c07980390c96195c32c86510a86152432182d1194233b40218ce725623ecc10082fb04f2332c685825b196e302c05e804b25ba1ce43968d2d21d11e5e3cb910719091e5e0b88cdd06960d3c67e8ccb0512017c65b47858a86151410a8229044a342c665861d078e16aa2a8c5e30aa11b868758cec8b0f0a0419d417199da43ac2c3817118de035c370874f0b9603e409081151a0a316491783c52b120ff22c3c171217231bc2c38c0b0f2e332c11c8785190a04d416583088f2f02f468492dc8f0b31bc2c38c0b0dc205c485c92df04b634246658239019e0acc30f8d0c8b0f31bc06b89650dc205c43a78c91190a047407c82cb22e232842c38797043e088c66592c51a15161e370805d0b0e1aa46858d2d19561d7c3a391c28b0f032401f8d050b0e1e141d38d0b025a340411e900a92cb012c4098cb68f2f1b8463780d702e21d3c642811d01f20b2c6768797199608e496288210c3e26a23cbcc85023a31bc01c80c10e5a1d148e146e18072204c65b804b0f42259466582191932321408e8d0319aa1b8439687450f2e34246768c0b02d631bc8e1d1cf1849335666a8d0c9933259466581710f4242e464c8d0925ba31bc883c1631a0d34262a1854904b6097c8f28ca092cb25946848c8492cb30948838c0b010605c44098cb70f42012c37090b9007204744b28ca1042e4822883cc25102632dc3d0804b0dc200e42a185492382328410b8ced02d631bc0458177190a04749044c2181ae3082875c16f1a0d3426676817b1a0d1e866818209817230920b8c8130eb603cc01c8cb70096082462c811502e232ac39487a11a0602fc8758c0a8f43082462c80d50f421d6c1e283b91a123412875c6590a86152406280c31996321411c91c102ee04d480247a1841231643ad80d50c96196432885450c861e8468292b506ce342690b8d008f43082462c875b0272214422387a11a1232c628a84a0995731642a2854707421b843c286a91a16) (ReplayFast.packedGroup 6 0x6ca08517f803645fa8fdc01b2509419600d9064a307006c8c151f7803650328fac01b27a9203e00d880ea3cb006c9e551c380364e728d9c01b26f51e9600d87a4883b006c20e50a9803642a20a8c01b02a146c600d934aa13f006c84f4ff380363fca7fbc01b1fed228600d88a082af006c0ab44b9803612e2828c01b20a13fae00d8feaa2f7006c8bd50e580364392873c01b21cd436e00d90daa1d3006c87450e18036438204ac01b0129331600d8cc49a7f006c69f484f8036213a7d3c01b1f4d418600d90608ac3006c2b0504b8036412a42cc01b10b1404600d9010806b006c01a4081803602028d2cd6d1e0e0f8c77f518b9af2097c75f46878d861a1a8b1d4ef28ad1c263328708915f19944574cfd809a33f28a2c6bd22891646199859084bb16c412e48498cf621221ccc65f073130760268c1c927b13d449e4ccb878e332a8a9c66529d1452e2f19498a287178c93251398bc64e8a89ac4d32285003e08a800e9a030e8c680511d87b2025a88ac217265110c627794bc80f301e4aa6436b88620daa87ac66f22c543ce3379152a18719bc92642f38cde0bca85dc13102661aca457c701115d0e6635c8398a15f19e493550018cde4002670c66719c116562f68594a127177c938505386664eaa7e6c6bd27993bee9ef8efa9edf1c4489a478b843a1e2a3e1c01b079208ec69f4795a4761404861400f81aa03e2002c3e30f861ce404f8005001e1e5267ec0c319f9024606493af25d60acc04892889e430f8c4984ef7822a035422a89ad258d3bb6742834b1e353ab63908fc7056e48842d8830e9d5719eca2f4ea787ae0fda73ec66b0dc937de34493e49a63456c4b34d0d8b8e0fda23ec63f0c8a11f2684c26f03f5340e2f9921a99bb446c35190f6992b3e949338fd2989f006c7ff86810b321fec94990190cde4242399c1c70e650bde33782f698571a6c34792409853006c9804c1d87520be25ffc03719b92c3605a8c98935b1d1c3e69358934b0eac01e80c302461ca24d0c03701661c724c4c01b0c9a1aac9a0823d229525ee00d8ff70c3a3e8a4a2c341222924f600d8689073a16041fe93b704224184872810f090124de347869b01d91b861e286e0926302ec3f1491787560ecc7b74901807200dc6a448f38cce090c614891706925102476c8ed1d120d2473e48ed869e3c82473c0b7017a351217cc03b23650b0e33782c305f1238608d810a812f095404b48df8f5e423c82a8869095623662d786d091ab006c040909f04761ab2468c01b019e3fdc84f86ac919b05cc0b381a4918f4e849499138917f17b42d0920c90ff006c02790ba815b02e4056487d8cc2424c9c44795807a0f8c1d5911c8b572194368456382de3c42272c2d106ad0d4e33f84e4865310a42554073a4aa078c7f88d3080e3199c8c5406f8cd61c34879406da15e06da022c331008717bc335870b0dbd01061bb8c4e807f19b42b1401d90e6208c929401b807e23b400d801d11e60ca4586804522be237c1998041008648b4178829705fa251201fcbff0037234400d86650cc2340a00dc87f06a6006c036801d0cde00fc473870b2a1101b6037887f06a6307400d806d00e201cc300829f056616ac681803f27a22382037c87f00de00741a9801b00da0104021804500e21e5415988bf053e21f4681803f1df20bc477686a50a9e3bda45fc01d0f2a239a456c70b2a1d1e56327866f0e1617bc2cc8d0d20610d4e00d88ec80df21fc00d801d0cde50b401fc01d066e23b200dc01d21fa21744348725007e1e5400d9053118d006e00e94ff05fa3fc47d6866f11e601bc00d833f108647541a9813d099a06c4a9688998222069a3cac01d11a223cc15a82bf118e0cfc8d8403f91b243f4432882b10461e5401f88de8f2b00743378043008a044c498403f91a243f442e88f3283a219441187d911aa00fc473879522ba4f24470403f91a223cca0e88d50a7617a435d908d119a23841bb9517079a17fc12e8836803b22b443f801d17fe23b200ec8ad11a200fc33288f300de01b40388073120222fc12488e7113224dc470801d183e0cf414a4937919a26ec43187eb11a2199429d88f30d760ddca8b94f70b06466c46a867b084a0e1c167884c9203240443f490f8bfa182245fc8ad10fd22e62f78c2a915b00fc44c88ad03c623344688043008a0ddca8b8ec50e1623b2456c899007e078c473887d84b6234447986e700da0104021804500e2180414f82b31d623aa47538df708763ab475581538db61474389403f91a223cc0218045007e22b460e81130cda158c68488bf1172160c43e86610bfa49da01fc03f11be342443f403f927a3254479803f10823f1ca91893d134a19ac487815313121c3487a4153927a2694479803f10823f1ca91890f126e054c4bd4937807e210440188d111e6109ca2a8936807f24f44d68937127a26b44d289a10cd62344479806f00da01c403985eb007e1c2c61586df0662131c48789a7084e26d42648988936b1344a8694549343175c2f78937007f096c479806d007e011403882b3134217f414f860b080a26243868f0107c635ba4d6c8f30086011460e866d0ac626d42c1915c927b010c0228fcd10ca20ac411893d11be19b4498c9310ac924f6022811311bd24c62e486c904b623cc0368043008a01c415985f90cda158c2cb858322ba)) (q (ReplayFast.packedGroup 6 0x8cc11c82f08e9b3b5c3a64d6b8cde0c143584d5f9abe02ec0618d6a9abf357c05f8e749a8741841fe4d419a86369c05f80b91a81369e6b080b31b4d350e05d80c3016a350a8e6cf290e89379609181171bc9371e78685011e0d36c605a8dd08c1f47346e38db08c1b183c2d6860c9dfb3bac73c834b1df952362fe925315a6533296ad2d521dd480605b8da69b3b03440404d97808e36726a5c25f291933b60268cec934b352c8f88d9681cf039c08840a1853e02823e2c74f13491cbe2fa83798cda3f6a004c11d24021cbc3a980090f8a0de2534ca692931248602480390e3a1d6449084a0aaeb180438953ed8ad623922e2c6c30b8a1b0438986a30c494ebe1558d3ea62b0eac98a523da48a48f46805251817e3cc638e8ed7a17e4be2171c66f05c61972769c271275d3b467698ed1044e086476b4ed19da63b4410e8ee89da7086c11482251da53ca611493ec9dcf3b9c79486051e611cfe2139136802700cc928400b928210ec00580130e7d55b61f18dc8aad73e3c6c783e31ef116e637f867f0b721be2002c3ab0009462e8c58ef88b731bfc0cd8fc08b6716cc2dc5567877e1082a8fc2430bd2547c18750918cda4242a3ec5dd10461f641f2947d0c0d260e3408982a0c7198c8314c29826a0334614546f8a8617d42ea47a784861e9a41cc6bd080a0f343058841100651bc41c55598cf6134c3765555846609bc159531f876a08a498f555183a207ea95fc503257d553e06a92baa7f3114406a91fea3b704dc2504eab856e198c755402f8a8615949fc802f03a6476a47dc1e3216e23ec8d7554d84620762aa0c4852972134c7f7552d89aa3e92a90c1d504250d9e1b39439073d54762e186dc9be31b9c6b88df0a9d30adc51d4df1a9d228426b8cd7109a2134c5034d719432133c5074ad38cf219ec5694d67856e2a7a6a7cb2d099e2cda6a4cd671a9e030c6a44d67817e02ec6f84d539aa635c41688d66aa2f205428355158b0a2daaa89c05104620202a87c60b208640fa7f3c6651fce4e9aa84cfef29b954162fe867b21fd540e0e98200a9ff0adc03954e989aa2822a67c41908260202a5ec5c72953014c1fe4a6994d213442698a6694d329cc26a8a68a9332a1c53e84cf14e1525633286691519523e9158f90922301c44888fc2a91b153c4ea5483889e1d82737ce591cca181473754778bfa435aa0bc683282d51266e892f91b0d3e2e28084ff1f15505ea0b86aaa88b10145a354418d0250f62cb9482916722cc2b988c2a87300c401982c8a397153c1d791caa86341b4877533b8cde0afc196933aa85b16bc31684a4a84b1bc482a9454a8230b040fe540d856e0c3a91dc3db2475501e33f94ea91e70adc47953efa35e2f529f0cb0127bf2aec2028aeea7ab28a4ab689f6a7a3251c4dc8405133d4f362ee84050c1d4f2e21383cd06ee46bca6490bd104e13f43ed83e4a17b0ddc85e91aea3db132451043df8bfa090c14f833f0dd6098c8f6883f07bd4f1633482b72a39459603e9164a78708dc11e82f6a757106c1568d0d0c4d4e8e17e82f6a07717ac81d525b8bce496c87753a1835606bc0dc8110a73b17fc436539b856e402a9c8c33f207a3f24880538d85ca07ea99bc24b266d4e2e12f92dea71300dc05e907ca6fb046c1d3845109211d8608d8760a6f7131c8ac536f8dfe13ca2d9c5b50b66511239fd2f307c61cfa9b5c0d902894d662a1866d0cb944de37884d1226d468637884d1284941ae26886f10dda41ac82a91a0a277325489d9110a41b17d4906532980720474060871c80230864008530582664c12992c0b327c14c0611982f28de3134443a86f10dd949fe34085970cda1ab2378c4d110ea1bc4a6e932524fe2be434093e50cf64c02992c87510ce13447e5527fa64a49fc43a84d10dda19ec9945325a4fe134443a86f115f549fe99288b8930719ac2cc898324fe4f9481886ab078a04e4468534b8c760c42992c4fb09464c942655329a11a2b5a992d3252652010a992c87526521344a6e86f115f21a04376867b26494ca626888750de21ebc8ea86ed0cf64ca426894dd26962a92994d34b26522a8a9a5c4fb09464cc619884caa65f2a94994c59929454c969f284fb0946132c0219301927a2b52378c5ff0de1098e12185fd053e50c41314365876e0d94a008476a5c34f143a15279879a49e484d52d98132061a96bc41b07f14b4e7ec92f88127024c05340a3849e028c0a4902ca5a308ec116857aa5970f1c210471f80961c7c88a47278cce078c393955905a60d34a158798a58f26a43a4c749040d4b162f685a10c494af635e948ca56f1a3493851bb8bb646eca5c52a78b421882950c66124ce44c4a2b5299846a0c22436c33f207a21bc7e387210d9e18bc436526b807a49ac79c5127806e00f41e685dd224e499a942c4c911714a0ea3083f6a4e3038c9c847ab8bee39f216bc243056e00dc01d80392a460cfc3d687ab0f221e6c13282d70c5647aa935c037007a00e46bf817d1c29499e21393da9ed70b5c7b58264a4cb07e475e45ab8fb216aa926c661084e4f6c3f687d9006e00f42f391aa900303640a1477f817a086440089648037006c3bf4c77803631da0a7c01b029d491e00d957499b3006c66c50818036420248dc01b123548ee00d9406a45f006c9b5522d80364c92848c01b2121488600d94a8a413) (ReplayFast.packedGroup 6 0x15c223819707f6014c1dd845f08ce4c1c874831714361c4c3738e571b6635a4acc88e707f2054419d922f04b637f411592dd1b9e1cd46fd93c094370fec02985c50d32065c874838b067a1bfc66e8e0522b23bbc6cb8a1b234a380a50dc6010c0a0a7c9ea91c713e6101450d4d979d8e365a702c15107f137f678f83f89bdf371c300907483ef07dc19d4481a28e4c1c2404dc780ae061a6d9cf8d1e1a18147cd4d979c3646d47234d6d834a11940d5405782c2015a6b4cd6d1c6637f46b48db29afb363c7108ddb1ad2393a02bc057282935a696988509273172414748ed833a09ee4768efc80af058402b423f87f6074c49c405782ce1a0c34c805683a7172c1fc405782d609ec35180d10936126411f85c5033a358c0d0860f0c02074c22f91471d360d1c3008ee91ad2015c6be4d699ad2365c6dbcdc71bdd074e18c81a112b6006c040865d03a650e41a38ee890c313d41fd423f84f61a8c70241d58d8e46020e9c069028e052400d80350cba07540e9823e84f71a3434c8ef7078a1804210806504f6117c1a391cc84f70f1427a8ef7033a1a8c8cd868d1cee12048a3834726a60f14300842101624464351819d0e261b6487b8db7051e3ffc430829f069e09ec81789d49def0f143008ef69cef1804792819d078a111c21080c91cee35b47198db31bfa4be47ec954ea39b1c4c3608319028e006c77481d70cb93c961e28ef78d46466ca2984209c0735b47198db31bfa4cb485588509b6f38dc6db8e031e5a3c9477b8f2a9f43022c9b54ef787523bda787d1590e253c1e6d591f11ac93ba619b87128e833ba43a04ee59dca36cc6fe8f071e1e011c8e7803923993e461a48f669c473e447d08f129c03174c0ec90609b27377c8f88d929bf71814abc8dd89be337c46b88a209b173e346c583e31eed37766fd8e009b23388c6c88ddd023a53328a6c5790afa40648a64ba7974e475cab48be4a08740fc821890e9cc7151c2a285cb298d2d665b88b5d09aa2d6272bce571cc556666c286051b190a9e15382a50101565e9a98d4303aa0a3a735c123022e38da72bce570c0a39aa999c11d1c052946528858514a548361ec933283eb07d49064d9da41a07d413c8d9ca0eb033483a55958bb2177c4ea46b58d6a029aac9c66b0dbd15960f785649ee702e40628db480ab3dcc02a558f9efa0f8c6ca4ea38442086c751492b8782451ca0093170cda24aa6f4c11d022e37a2ac6c3af07523dc22add5510ab61752ac5c139094148061e291189da302d405d8d469bdf1dc498d8ed11bdd394632186590cae43a2724ce511c6a1814724460f8c1e480238fc1c70e3d004605b8010a33b19ac8ce55898d5a038c16e557389963ff2164cddb23e2363a0ebc0e90592075c147546f80d22352a08c0c711a94ff66b78d950c0a361a712cdff1c4a181470e53e382664c5c1c4914700624d6417081049ffb3ff47c753198cd644ce19b92709ffb3c443028f9e9d9b197435682d91ff914ae33f852b26893b1e7638ecd1c35402606380929eff402473c42df85be44ca78cc3c5084114ae1a38f190a563b9c27c81ac9e33180437f8f7f0a4e3c627bfc52b09f21b0c0d38f7f07f6302c98c530987ae132a78cc347293114ae29584f91dbf476c7fa8f189d4b0b8432e4dc79d4a371a6e7ce471e4e3b7c6e781190021023e04780a6a42312c42654f7f9efe069a722c0491c89479e80b941105e103c632c865701e145a612588588253037c0944f7f825e04427b9cf0328dd09ae80b82f10cb209aa78ec14d0995365e0248d969da31dc4768931a9e070f049cc4d69807a00dc6b44ee9874a0ecc7814ee7825e039a752c34f1dce3a947934ed79cae371c5868db29d6b4ff477d834d1e3938167028e9a9d4b14043b849af84ee26ba6becd7d1d6a3a941118ee89c0b3bec7028f269d373a6c74846f38de6196442283190df91bce37986fc9a433484ab94e819dae3a027b6c22d2a4137962e185cd0509378e2e185cd050536a62e391689ac737946f1427b9ac630c46d4426b84f609aa78fc5c727c53c6603f806b24413b461d783a91ed937ee08e81231bf5381670293fc9c0304740918e009c0b18147024ebb9e32381c1688eba9d9b0b447934e29a3ce08cc13791330cb9353601c803d006e35326b0d30924223b426afcd5f1ac137be7bf83a31ee5365e0268d969bc738a46f181191bdd38161a6834f1e3d35f675a8e049ad335f46b44d5f8182357a6b0cd5f018a02f46b04a23944656344ea458188c61602759ceb3044208a476640f181e2412a495c54712553a6e73b86051d35366e0248d9a9daf3b5c78c491787f20e7e1fd83d5073d1dc606181b70ede1dc43968cfd122d183e060860ea40348043074de5823a3792379c6c30de60c5c32e5201818a480275ac227043e089402b8eb4ab0f4c2401981cf01dd360614f8c309afb36043028d7caa0702c42108d5e9c0b015c7024eefaa060804768c5490cb9015e10a80571da1381611082291d5d37ee6fd86051c093b5e1a78eee93433b5c4d04a358ad628d26cdc04b008e366aa8ad51516d13ace75982231e595616028822d0101523e06b921c9f173e2ca4752cf80724b3a6d8c0c31b6138a608f811d022a38a200cc019014d560e0288080a99b55e499254998e2619fca014e759cea3e4c1d48f809ceb0ecc1d28f869b4f))) (q (q (ReplayFast.packedGroup 6 0x2bfc27a8b011f3a51d4204833f0bc22b8231ec0570c7a2e8458e8a010e9a298231ec057160218f459d8bc915060cfc21382b70cd216ec33c901c8c7b015c31e8b33142a29e43a6c33f2a46423c43b905f203918f624184d109ea3c34795834f0692141c39186f08bc32bac26885e08c1f543425245e190b613a6437906a88132cec2048b4689af17844ea440b8b4216a42c1891b213a53dc4a3440989a22cca201c5e529fd0c4612190ae85bf183c7e840ad917e19b408982df2291015e02b88d103a5015e27a805712420ce462c86a323361b6c7e886a70d821a0c98c866b066e0cc44688297088e0fec11f83f900a611a422f9307056a174ca328e2919ba3db4aca82951b360cf426b81b10196058491082150c7a102c2018409080a02b41aa87b7062213a46ac81151aa113a6ab683e30e9a3c8c70a92e71d85102e27483b314a2545420580ad0602269408a8e36815b35343968745015a36846a293151b9118f61aa87b90f6e208c7e3860b0b6e17ec31e8aa289af069c09e888b1a82358c6cd95951a9a365c26b8d8b1b2229446a994cd1bad135e28081b706221dac3b787b710821f041a884d71e52243a445ce2b1be639c41158e7a85af266c484888b05ae229a696d009030d3166300805712420ce4341866b09322344495893189ea0fe449885c702de5282495cfa3019651bca60431190063f1c1888b0b165e4e9c58c4921925605ac0b7816711a22482495c8d1126205ec0bb88d1126205cc490c86108d218042238d7d240a1c4a25dc42f097523463008057078a48a2399c68309362342274cdd923e23632050c5db208a34f202bc60100ae028432b85cb0e661b6c38984cb09d212ea480c04f021e4382399c05701421ccc62c83c50c0244640bd890102de111c63c8c151926357463149018142172c2328c0b07f91f8632586570cb2190c42284ca8e67015c0b7860100ae028467f83c92ae2544c2a192390d5206040c18ce9198632b463c8c4d2aee1cca050c05702f61f84087846908ca118402780a10d3a1a0c6d995970cb91f8602b874182de3f92233c501036d0b8683083f483ab406419982fa8143015c0bd80a0816321444d6875e8143377434180570c02119c230846508d202847bf8f1900ee36cc307866b1d990286300849900ae028488c846708d237740c084471e3202c40ea82e08c1f34b426542e18c1e0b846b78f051e021d046da460f9b2a3e1c7be87411bc10b866a6958d044e0b84307811d1aaa385c6cc87419a02020c905460f800e1cb4000871d0e8a1f240558d011b950b860038e191b06373408e89a083ab11a42328db308c21a0ca008f030cda4d6435682d905c2075449540a19bba119c2328e2308d2015c0c08499088e060c73a8e25023a00e49fe8d5f01421d043078f091e0a140402681b726361dac2c5931c8e833e4c7c3958f0a020e040db83590ed61f24981460f844e18147c092250e720a7c1a692df1ebe067473740a19cea389408e93fd1abe183c0508f090a021d02307cf931f0e14043f040a1844e18147c0804d0141119e02b816f00ae37740c0849b0932111c2338e2d0c023dfc88c860f1ca637b4428875f0e8e540c8e78da48c1f359405e89011bea3a844288115044e1d7c4908ced075e3a3c9838e8c88cf3774300849908ce4464307446780ae119c0c193fc8c1f111c3078d5a9abb37ec6db4d5b9ab6357406c92bb0ebe1d1c4d48d468c1f111c3078dfd1b6e39626fec4471bf60a7c6188da29bf7036495d875b21720a7c96f460f9c6a0a7c6188d9e88cf3dfc2238e6f08ce392408b80d902161d6c85c860f25bd119e72481170f420364085840508cd37769028ddc9bdf036495d4ddd80ae1b6caba4dc7810a47ca6dbcb951b69001605f80048f2b030c3ca4d818bfa458a6b4c11d264934e6280922a9a4353a455449838bde260a1efc5dd07bd313e0288c4e83a734840e94c19846a4e32370c5270dc116963418c1883eb16940fa436b87aa0daa5ffc5e327a523461e288d0943713d4a8d48e78bba53823f1c0bb17fd1b5e36291f68d0f19bc8f2460f853e3c22072c679209d015e02b86a70d5203947fe42ef8c024d32072c601078a446407242e189ea069c23483fc81cb015c35388e680af03940bb8057282908ae16891b480af03940be822b01ca05dc02b86a305de3a6c6ee82e11dad0bbe072817d0d46119411580e502ee015c6b1860f1d36395c77282e1869e3cb43028f268457180490080e5845605cc1708d3700ae039436b82e114363a746af957304561a0c1e48d811cd60bbc2409547036e1db485c8d8f1cda55ac3f142ef8d06117469c8d6885c308ac0b9822b0d461b5c50d8e9b1abe4b0430085c50e261a6424c868309ee4adc9f182ef05c249ac759868708c2117c6db804d1c8936de7358db68daf1a0c36b822b1b9e371a36bc6d704561a8c50d868325821b048994dcf8c8654726e3c6c1263135a634e8d68943708ac02b8601078a4d3478c806509ea069c06f90e1143536ce2e783fc943711ac30090270cde0cdc50d8d81a04e118433782e11a7219726b4c69105c249c250dc7130d86501402780df204e11848708ea4926313d41fd8469034d08ae11588e79bb63c446c08d8e88cf42ac498422b80ae37bc11581af89ea0fec23481ae8457371c6f785c509ea1a8c8cd86010d32) (ReplayFast.packedGroup 6 0x3fc32b8683088e256c00d82cd0d4e132c1c18d3318ea33942688c5f023251fc61643839816043c9db904a859b1a0c039865712b6017c321849b0932132c1568733282230b468f92fb18210ab603981af0b86126c31186a9219234520d7c1af18ee01ca0d7c073035e172c11fc4eb097506be24c80730706150c2a28057035e401c90295610a86151407f871315f228bc33c85ff16822e5c9b28bf6835f01cc32b868300ae06bc27984f70d4e256c37e823f251e05dc0b99246847f006c3f041af8a8a03fc3898af915fe19e42ff84f51a7651d49b2840880e701cca3981ae80e706bc039849b093213ac9a886830e82222a0d7c2ad066206bc56081af11ba06bc56d8499093601cc2e282af11a20ab40d7832b2212503c85a8483084e1784330919510c61fac21f843d06da044c82c908d09ea274c16686990c3e4cc49d7823e859b28c42138ae915ce19e40f1900b059a3ada468c2ad281e06bc57745c5835e015c57542ad89ea0ab218dd08f26710ab618d85c5117205bc039817b09361a0c24c866b0e160ab40d345c5835e171456047bf80a60fea2e2c073063606bc9a385c515de2a7c19f85e1232a21747d6905f15d117860d78aec8b8b126c341849925a237dc46c431d8cf24e7218dc057035e2e4459d8073052e0c6c902833706722fbc5418a1d067e090ca9187ad211e1e4443b90b720be1d345f0431b97922cec5f6920517de0cfc2f0423f8d060cac3639271065e51940c3831d047d0c66163831b22fd09661a58f66835f0c64341849b00e617141959109065e052c46880cb02e61efc12b9361117e13d4943940112360dac12c86ad0c3e06ba12cc2570c8a191c193825925da00d246acf8524923b8a468c31902960d046b647bf86820c622e2c319066217123ddc6ff1a4d1d061a087c08b8b481418c832f00e61c4c18c83410d0612640a590670c8e24ac6b64319a40a01cc2e2831909361a0c24c866b0e161d04156c04f05591d062e28319117205ec3a042ad855a235218cc5c500e6126c24c83190f761efc468892185562366156808091a3240c4a6840b12c51efe24c849b00e6171418c87bb05560ab40408903067e1efc20588da8f7f26148d0894286331a0c2759351055e0c623ddc0730b8a1eec30f849b05560ab491688608f77126424d80730b8a1bbc341866f055a23dc46a42af855e0ac404045c58f7e0ce446c85c511a21a8c039829700ae24840d8833f0f764072490c8d90b8a1efc46886d90db61a8c34186c1263219ac0398057067e466c57c905f10de3f1c27a8683093248a4696823f027a458246cc057154923463df80730d0612643358339125648a449847bf8e2601cc3df849909d64d4424d868311170a9c18cc42f06320cea3dfc05715c213d42e284d109963e722e2c0571601142e38284f2863348ec25d4073a40a01ca186c6d1285a1b3a039d03500e507de0d68319034d039635d8679222e420a056c5ff01c901ce03980ad11721c2c2f7816f02f6222a056c073015a513c5658ac103ee0c3455f840baa020cfc268906b2a1a21bc252872111b10c3658b84d1211a2a8c5829041210507de2418b1f17160cfc26884f50de2132c39185c4815b513c85a80730936126424180ad081607dc5ae8bcb165e179c330908d067e1b2c5e341f7884e07dc330919510c621743f58fad087a0db4089830d067e417c846945c861b502458541f796de2cf44cc908d17d214f42ff8679061a2f8c45f85ed0b4207dc312841b01010c36213866506ee178c7f387bf087a0c3495e87ec8817120c265840b0a1619848ca886310ba1fac7d68a9d067e540482f843d06da044c8468b6106ee2f3a285c4cb0816126c24c8b35130a2d9419f908d09ea2f5c82f88750e46142c2e385ed25ae50045e9891b06ee3de430989208a17261424188d10c46189435383ff0836142c040899b03ee22fa4cdcb6528022f4c1bb89099dfe0d3c79148d18d46429c48d440b89a2102c42d915b10de41ac19f8a9688171344241840b067e1bc439184f50b8b141c7ce8f0d0d4e0d3c795440b962243048d040ad80e6120c468840b00e6126c24c8909117e044c0fb9317004e020420d88bf03ee12640899317004e48bc24d86a30d0617146ce80ac9213120c039840b0d46132c353940112420ffc4848bdd16ce2f548ca837710ce3bfc791872329f1248627a93569213109c1ff89090cc24654432886310ce1f643f58723087e142c07981b11576179ca699257027a4b62484c42717f62dfc33283cd06ee178c89441f783ea07da205c0730936126434184f51212102c31185f1297a0cec040866f060a1ab2484d2d70b8e429a205c40b137e246a468cbf1179a19842138b710bce1b3443187eb087a0db41bb811317c9229e18280809117126c27a90a70c46519c48d47c189d64d44832463da27e205216fc5970e5d01ce81a80730d321a8c3898ee90d4e1b6c78794730c7901ce02b82df28e60ce419b8057160201cc5c88b1d17122984500833f2a461dbe7e4906a80e7015c19b8339160219ac34184f50ede2ccc5b18a1514f20cfc2f59523056e01cc8478bd110ee417c3e0476f8cd60ce419b84270ede2cec5b68a83143a0cfc1e682b70cd217ac1218073215e2f843e0d44115f11dbe2688f9d1e26060c0bd8e9f069a46846c9474d918e2be216fc2df0996)) (q (ReplayFast.packedGroup 6 0x366c09193329b3739ec08f8df28c7f18fc322847a9b2f017c6248c75258634a26cac10d0611297e13a882114be526a6c9c2271021364624d8499010136362cb83789b17007c5324d85876212426c1c1211bcd35b61dc934c8893112483946fb89f2526437d4d6583c617941324d63917e09bc97b4d5da1062be26adcfc72819356689f951693071c2c4c14d559b0e1b6c6c24d538bda4a9a5c6c01f1719004e336801293fb19ec26a89fc9a8b17f46a24d518d02165c93640e58a7a03926a6c33f27891c3e387955a9a8b19ec26a90fe870f09441c34d15a1822c0a2cfc66f1a290e561ca859d26b5083e107859f273d345645386ae91bf04b49214857aa020cfc46f885720563452699c58306f134b60fc94b09a4f198432f8b1a9a2f08d4ac340a1853e028268ad34b2775337632786ae997f168445f8b6f0d6531de266833d02b64a1c8fd4c719e9e39042278f5698b319943e74c0b8d0219b492e46398cd218e25fbd05510ce34f25f6d08f10d234f25eec831034d2f1e7768f3682af195c325865902ae21125d4c20907f92e7e2e386208b9f173c1fc4b8b8c9e1ab25c4c6450c9a1ab21f8c3f107ed130676880b31b5512e625c84c09707378c171827c96df08d40fd4b5988724aac52fc23b0d6100be52f8b588027004c0174a5f9f16297a5accf8b1d2d2d560e8955e96230efc9cc45b3a52616ca36cc6d90c2a1c4a583ce7d0e252c16067861d2595297e74f84fd1d25282606b92f127b909c6769827100564d824fdd5291df1264e06b92f1184126467d0927d239d24ae36283d722d24dc244fc44b074e124241cc6b30d5e19b493045658bea15921e3c3c722311eae7cb8e4f08a23e12372cf971c9e3e142288d7c8c83094414845d78c82192435841ff8e5e07fa00ec01d29b916ceaa8828e811f0324047450b8cc2197c3318a5e89af17a426b438784220a3a192c0a501a106be12881ae864333d42d986e528a20e1c3d580430642227c5e68bef17262f945b88a21053e0ddc192933b027a4e9c89c88070fb209747e6432594422f945c58a8686430e1c3d580431cfa175c2e494fd13f6227c360850b053e052c190832503120cf4327865b058e0b749f48583208619ec567450b97922db45f08b912a5e46a4a644387913e1eac021850b176a2cfc5e68bef17262f945b88a2104860a7c7e6866506ee3bcc3f6838701e6470a285c9fb0a16090c41c813d1256062c04c826292572f244c8899316da2f845c8952f220d142e5978b251616142c59d892b163127f62fe904e93f728745088a0913fa37c44f8892b8bfa19ec8274839867e210c847887710720f7c5ac94dc90732ec42568bc8901314ec35f82b7274a3f0a372c3230b66227c40486e510722cdc6a78b2d168a2c842429111162520e6372889f06fa20e4021892b164e2c5459494df160d24ae5888b1d28ee2c1241ccb2316222c5a372c89f13f62dbc5c1866f066a1b9402185d710722ef45c38bc116b6537c266892a9073133c5888a0517422d541218405053e24ac41c8f431de617ec1f9897b255645345cf4b8393f6227c5c18bbd14e23a0c3938e7d0bee283a5c1c9fb16222b2a5b7cb8d16222eb24fdc33f113e1eac02189fb09a21bc482a8b6f155a3e944fc83df17052dbe19f86f120aa43bc5888aaa96af19948db91b893f70cfc5b78b570cf6134c37688710fd62abc87d89fb07be2e2231cc2b70c712e2e0f18ef320b23af25abcba916ae0f7c5034b6f97a22d7c1ef89d496cb1afc9cd4b61890a4442588c4851e9129462029540945f55bc96549a58bb617f4a8845b3a8a216ca4cdc5ff131b17a4a88494f9f8e1c84a8f48a7860e229a498d3e905e524ae7a48e8309fe3d4246ccf491d06140c7a148d18c8a1934355473391a21ccc27f85011f11234674a8e9909fa3a42445c91b0d5520267a48e8309fe13bc7a847e18446472a3a0c24b00691cce7c685031f29188e74e8f9709fe3e722f0c22720f916ce19185b28b8b43bc82a86f08b6716cc7a98f491d061c4c28184ff1e863d4430f83f31de63cf46df834d1e6a06840d18e5d18e238f22d9cf491d0604942d98bb3167a2f2c5f8833f10122c346df45b38b662c9459f8b2f0a1619ec89e8b188b673a0c5778adb067e16cc26a8ace8b673cd47a88fc5034638f4a098dbe8a170df459f44f7a86e506c3b544eb85a2097c4e044bb9df63ad473d440989a2109c2d9438396760cfc5f742cd8c261752106c3c9078a18920d7c20d051d03fe02f83af0746345a039c07301fe1a0c32b84f512b503fe03981af003603fc6e781e7066e1a8c35386570d06150c32886431dde017c2238d351d66339463a83af059906be0c1816f030201cc34186570cb21944321890121d103fe07f807300be150c0d7823f929e26341bb8934835f01cc0d7805f088e006c11f86a30d4e31d469a8ce5075e08a4166c2ad08ca0e0a156c05f007a0e3c62f804909d508fe03981af21020ab423182cc835f01cc2e586570cb219443218683030205bc0c184cb0976119487440ff80e6172c11f81af0a1601cc2a2844701fe119423184090d461a9c26584f700a232fc68993ed1a6913de95c838f00be00f400d8c5f1a2634d46728c75074608a4275c11901b243e2204c073099634da156c07300be190c223801b055a1ccc6168d1f18ea48f468940ff80e6) (q (ReplayFast.packedGroup 6 0x8dc0a780e102ce0bca0a7c41f18de0034665823700d2316c321864b0d5e148438680190b9a19642e193c3029e20b46128587031d20b620f8c6f001a332c321864b0d5e1484118821509f60e3c95a8df3041200a4416441f803200343258643083e059c96487a902ca316c6f290d50e222d623d4c5cd0f51107e00c85cd083e06744098294883f107c00680190a322522416cc031059252695a820918860ab400d49298b9a170c8b88586883f1734006864b0c861aac62d85c312da24a40c78d1d050242cc2a18545221e107c89180191976252419d496d801a192c32186ab2166150c2a2910f083e316c2e180190b9a023c0b5827f2562252686688a6925300640068521077b05bc67c42ad80be150c494894906ee25b200cc00d0c9615242a38643077a00643578c6f199614840348cf502fa0ab4080911d00690ab66658237055900661de800d00321464290899703160b9c9e349978032003429083bd120305f467a4019801a0ef4098864b0a86151432186ab216608f4887841f083a21fc00c81a70a1e062c2c8c2e722dd006632586430d5608f462d92c9026217342e1817d04fe00621dec00d077a31bc665823118b6304a00cc0c9216600621dec00d0c96150c2e185450c8616440c3852107791646006864b0b9a190c2c887110a42062452f87a990260a3a2c8c00d0c96150c2e185450c860ef635590b318b6265c88740299a22017a006c00d0c86192c3d486af0e2200a210bcde5111e558a014cc6f2536006a006c6430c961ea43578c6f0e224a6c00686590a86152401482f32a16164486190e0805330f400684fb18fa1ea463792b1187a173400686430c961abc388957119fe081c62384fb0b8615142a4817f204e04141c7802901a6029cab18c4b202a0ef4655882d18ce314c67781b70ed61d6462a9217042e329a3d4cc4709f615142a48c0f259231cc3d481691a8214c429c86a5252e31ec44192a518d11ea60068c0f259231cc27d85450a92062c62886a50a2231f408092971202288c3d44901920204a23d4c883071e37cc3d48c4300a64382628cc73181e4b2427d85450a9214dc94b8c7b144637cc630838f0c96190c3558c4700be00f42a2854720fa1ea43fe844726164c6c6458c5126fa321a63ed027144631f262accb9242e32f2629cc53042e315263ec05f06da320cac88c09204231b2639cc0f188e13ec2a2854902fe14c429c86a5252e33ac9528c7318f7137c0944c73871e31a6511882c98cf31ec10b8c7c98c332b410b8cc298bb320c0928cf2981f003427d8c0f0017311c02f8cf319e230240058c40981f300c62384fb0a8a15246078c3d184a0e3c94b8ceb1be605b441649419282312262bc38f00be0db467b8c41193a315c705822318c130f600684fb180930de6458c372586319a607c6a50a7205b427d86a500be567c6974c0580be33cc62092c318d91e266688c691879003600681670f110ab681382ac919b0404870421f998e337c10f8c9a8f53311c02f803d181d1e2670c800d0f1231bc0c08531190a1c4467f82ad01be137c08847898f12003470c8c4709f61a9496482e70302409c3d48c0505122332602ca23071e220c6f9882c944731746fa482d80be00f498d8c8c8f530b9c813838f2592311c02f803d06da17342a185c30a8a15241408a2318ba1ea494b82151c511e260be800c840f32046508c8a801b13ec6398207001a31bc68e8c470f12300c4168c050096348c623805f007a4c6a103cc4700be322c6448207186d309e0268047184d348e10d8217193534762a1854925620ccca854c0fa7e2303c6454c739c321c440068c6f0c96190c52f882d1825311e02f83ab075a3472006cc0300be0db470c84fb0a8a15243528d23188e31cc0c38789252e3524ab0800c9a931734866801a99770cac0a7806900ce0c22639ce190e22192c2e685450a92190c52f9297051d311e02f836d1c321a946918c0309f600f40c18c732ac230ee3c48813110630140258c3b191637f4812400d80be0db46918883001a3012601cc4725d11e2602f805b1a92322c644820780163002006c04b00be00f4394872b21721e241039115001a32949798c0298e7060c02f836d1a4600f42a285491abe4a5c6608c05009630ec6458c371bfa388a61dc5450a924a5c602804b00be00f470d4c0580be301465e8cbb001630ea607c05f007a1ca49f890b91a3a31cc7908c0e9c5337cc98d4e2580be34a468f8c4900163042711c1212049386e623931a9c3314e40c0853909f638560c18e0580be34bc1d6805f1a5e3494626800b1829380e3258651106239426fec05f06da41fa6fdc05f06da34bc9568d2519ae313409080c504324b3a68cc1590742017c1b68d2f255a346462693f918c537de36d84ca855b0e3c02f85450a8e34a463a8ca919ca317c1d68221243203643af82ad242e111c9858d129903049c0928c80998f337c6634df59916046c6284df38096012462a4df184f2306264bc8131981086610f8219192d37b603580650841378e0f6826722fd377601580210052093c8bf4d1187460eb46884dd9a06e43dc0fd80330701373e1f184ea9b93015c2954da99b520fda4c4c68308f218fc23d8053282e26226dfc23d1b29087610e8cec9b6f1a0c24a91929b4b1a0c335959300e61aba6d0c5c90c4d36769aa86269b37) (ReplayFast.packedGroup 6 0x16c3f086011b921c4a039c1e711720aca014c019001a001437086a30d4e00242a2854700165314613956109f6017c01e836d191a347c6cd8eb30ee100660048005001a1a9c947400d9a6e00260c08008801712540394009800a002428d8073030605bc1e2851b0051002600480050c96172c32b864300161ab428e86db02de034c00580050c96190c00486ad0a3a00342788df6801b0024006864b0c86002c35680050a3a01cc36d85cb0cae1c4c0b7807901a6060c0b7801880f3196467382f70b9a0c9c3774019aa76192c32881a31ca10036002864b0c86002400586ad0a3a1b6c2e586570a8605bc006801903aa01e4069c4c3099501e62e6828c8033192c321800900161ab400680050a3a170c0c1816f0c4a1b6c32b85cd0cb20bdc140833b00321bcc265400d8b86002c31280050c96190c00481530d59002e00480050d4600340b7800a801b150c2e1854519ce08dc31395528017002400286a30a8a151c0058073298a309c00640298c961944250953b025e3942006c05f192634946568c4d18f233a411087c525cd002e00286a30a1a060c02f8c931a4a34ec6198c1507560f8c206400982de0014004851b078a01ccac54009800a1aa43d486a70a8a151c0048073298a33540c188131106017c01e8c931a4a313463c8c15023a4c52004c005092a14347314005801233d400581690009002e0058c6f0052002400692b318b6558a006c00b001231bc32c901725620014321864b0d5e05b410b4009805200140058c6f001a05bc00492b280530014006805f0a8608fc00d4005801a002c6378005001315142a18008800b001467a8029000a4acc00582070a0500a600292b302fa365a004ccb3145d0016014800b18de190c32586af111e002c0028009005205fc63786430c961abc30d929b119a22c2014c0090016558a004c181000b002c63786430c961abc002800907da0612004c00b2ac6002c63786430c961abc44786430c96002c3578c6f0c360a5c32c90172562343c2c1800d03ce56042a1854514fe2a0452e8a83150a19942c44005801631bc321864b0d5e17342e186db000a332c6598c5b07da08dc14080088033173432c833b10961c4a004c00b0c86192c3578c6f0cb24f0c006833b235a1c4a002c6430c96002c35786db18de003432b8659099621140c18d1d000a13b403c40058016081c02f8019043e00242c38029191237f4002402980be0db40148c45117a086460383e325ce333c3a9873b2715002600582f5083e0064623805f06da31ac1a78c3f19c6301c21d800880f3186c3894029843e311c02f836d188a22f4004843b196e55ea005c00b0052059c67a800b02d200a61de877303160ef403c800b259204c41739027020a4ad4069820919aa1dfc352802914460e3c6948ca91a6a317c68982f90ebe485a3bfc3bd1a6d1dce1de890100150ef60058079030205fc9648de5077a1a943b943bd801601e40bf92c90302192c32186ab18b6204c1de47738962166e11c861f08710ef602f803d19e631b462e8c09193a332465a83ad04be012c3bf4079801601e40b38cf5001605a403cc00b00f20ef4959818b05ce409c511850380be323468f8c750b3630421dec00b077a0604ac043bd801a01e41de800b00be150c11f88cd18f90ef60c0800a80f301e41de8c8c80f3311c00592c9001a017c01e854300b601e435283bd256634a46548d35024a088c2a7898b26350ef60bf800a8433329c2818ca480f3002c0bf8d368017086464683bd043201e40058c03001a1e240c782191806002c03c83bd00b61a9402f803d06da192c32b86510a8615142a48643184a4ad41048cd50052228411a8d6123820b2c94b8cc10ee52286006800b00f208641de8c030f12309495a820900521a9462b47898f1222e46f6801a8f131a940b587a900b61e223d4c05f06da192c32b86510a86190c11a82e51ac11e2665d86a50f1224a430f922907420ee466a8ca9182234d4616822313411e2602f803d0a8a152416592971142220c95a8df3041200a43b9c7290e9e017c6948c4923f2317a1decd37043301e4005816d04321a941de81e70db61c2c0a792ab0963332402f8543181232746a58cf6877b003403c85cb0a92151c265921129523fca10cc3bd00f301e40c480791a6e002c2588219191912c632586430c3e297c0c3421980f234dc3528549030e37c402d805f06da150c6948c4918ea34d41d6843b01ae325caab8951291501e625881e70b86190c03c86df0d4a053c0058043030a003488c807f22ca196480240798962002c32586430db61aac11e90b3043201e443f81a6843312c436d81e70a9230640c1800b0c96190c3558c5b19ae1e2411e8c4d2166300c328807907e621fc0148e5100a2017c01e8219254a1ca43a787732426318a3c4c05b18fe02f460044b1801a1ea220fc78900bd0bd661b805e80170034623800b2566107c712805f0a8608fc17a80d3128234a220fcd970017107c006800b2546323c2588df72b01002e20f894902da002a4a4c16f083f107cac0841f2546003436d87a98f52132a416c32b10611ea632b94b48b0f3034600441f980a107c35287a9188e300c02f803d2ac2060c61d441f9c2a3012146c6f50519053e02f836d0b86152411a91788033016c64480c518fd003632c800d0032107c6378ccb00f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36e16f865101b60dccaad40db8992131416f85110a42194485a84fb0ae617f4306941d01b606bc556886d127a19e455a458f8cda165c2fa926c835f534c09e866128ae21747d685fd09f60fe494681a729ce4d542e983d9067a4c1c81f8c1f00e619dc2c7893d021a0e4c7f589d7054e0a3c0d783252b05163e330945710ba3eb443187eb10ca208c3ec92a1283a109c2fe820911ae3634568837729ee454c2c688e7087a048440840db8cc2515c43287d910ba218ca0e8a9b152e232449e94d301b62a8a2b9c44505bf0b7c3288b0106e72b1c3308ab7154a179ca0e833f0d962b5449e8af885bf131426490b50ca20b7c3068661283a0dcc54b8aad067e24f460f8ab486e71984a2b8865104620ac3ec885d10c650742fe85db09f603fca6984cd0a6e0ffca8c934924a6182c1b98377044e4d0c4b287390f96163c2b980da8c1b2aac2fe90d715322af4436893d0cf22b1216fc65115962aec33085db22b6515c26688650a6e1f643c8882307fe4d241b6837715522bdc336860d13ba1cbc16f858329022bf2306c29f04861834130858326fd19460a5939286df0cac87a41cb8c5619844368b1681b717f43f5924d0bce0f3433084270a7a19e499f884d26ca02340e580db0286005c3b3836f218a10f4221949302421242321c6431f49192e340913a8c87415443a94dc8c4f105c85046258f4235ba30dc1e30051004e36085f3002517562ee85eb145117362ee85e3172d07ae2d088bf197e1acc0f582eb1bb1172e4428c228b8749641f445898d0619bc35782d9083d161e2c1948c800b00146ee455b800a53422a4c0051bc5151e00288de8a8b001449542e3800a0b8a166c0050599150e002928a8633001418c451f800a26ba281c0050ab513b6002958889d700149214093800a024a261c00524e113060028936897300146154091800a0242258c0052a4d107e00293bc881b00148bf43f1800a41da1f6c00526e50ef600290f281db001407642db800a0b6a16ec00505b90eae0029320871f00149444303800a4902075c00501d50be6002869081c7001407142f5800a1752173c0050cb90b96341859e85c3430482f8afa855b40cca6e428d8fbe1042140c87b03f21a941784267805a00cc1ed8858847f0f342ed86b928ae49e48b68864843f17f4a778d3c84330f5c9068858842f191c66e420995a640f2103c3f107f5079e25c907083ab199c40441d38f7e0b820a9c1531b490566381870e82af0264260405f8232017a02dc49900b5054e3868db6829f099c5aa40ffa08241ec31583cd0c6645d42524047808e4942078c66517fd01b6092806c81a700ec3f040798cca4f2a039c5e90f4d017e10d830280b718fca0b40298cca42f200dc03b0e3d006606783c5213d00360428a088013090c8834005800a006467a4005801a002c004806b0036001200cc5cd000a0034004851f00a201ac325865723b651c44ad400d8012014c02780050f2e0ab462185cd00a251c2004c05b000a00a406685cd001a04dc1e2817502f20024ac292470529002600c800502ea00242a48659202e150c0bc88b10402003402f86a30961017e0048cf88033002400c800d800a00a40b1817502f20032014c02900b7002467a40298012001402d85cd0cb2190c0b1817502f2017c03990171162491c014815700f2010ca60822d052901e6002851f099501ce002851f0012170c32186a70dbe01ca02fc00502f205d42e686590a86170c2a482830032405c100805e80b7002467a805b18de190c32586af0012001432c817502f2405c458888f0012196402d800502ea405c0bc8c6f2562017e32c90171162017c1b68cc918823274604959109d6336a02dc00919ea0014004864300b614940b1817502f201e411c802902ae132c0f38043298101e6002805b02f2002435285cd0b860a0c0a784b080b7001400485c30c861b7c02d816302ea05e4039c02902ae132a02dc00509f605d40bc8e048013001400481370016016c294878480b70024005800502ee05840b98e630053192c3288078803706f48ed4009800a00240bb801b02e6003632585cb0b9a152481680f11fd606645d44009800a05cc004800d000a05ec02f836d2ac2150c0bb8d291a6a347c6088c492aae0f8c21d8b4e801b00140b980090c86192c00686af000a186c52f823b0196016c039865100521c4c8c3801b00f30664728400d800a05cc00480050c861a94065864b026a222c410823b298205841998e02801300140b98009000a192c32186b10b8618943d4817b001a1734140805f02c234a46698d1f258231d46248c1125ea02f464b888d0876523a014c1bd0009002600281730052002432c8d1d05ed016e0bd80048053002400292b102f605cc00685cd0b860a0402f8cd319ca32a468f8c111b9e3122006c1770009002662380050a8a152466c86a502b2335400482cb05ce0b9494b8dfa801308f4352800519b217342e1917102e605dc0bd828129420cec4168d18800b001400680090dc2074c00240198d4e33e2004c005001a00243539562801b33e4004c0290a8a151c002800b298a00646139561001205f400686a70d461b8407f816700be323468f8ce51d66304463a812307c61f8a014c0090a8a151c002800b298a0064613956100be00f400686a70d4600a47fa922700e632346548d9b1a6a) (ReplayFast.packedGroup 6 0x36d43ca8f0925f21d143a190df0e5a3c440c083611bfe3c0406b931280ef3c443e28e7900ba35bc01b87490246011c17e80071b6a1f8c6da8e7921be06046ff83f323e235a42008f0880bb1d243e28e7910123c42023c8110fea39647828749042a01ec03b806900fe204c6b78db5017600dc09180471e1201741438f14808f0e94023405d80ba246c210480983622022409cf1103621d24404c2fd0306437a3facf110fea3c140b6880910231f1473c48099ade204478981a11011204671a84551b6a4be43a2875d2a9e05a46ff480983621d2417e827a8feb1d2417e87c511d91d263a48f1103063be23f1c0bb042a3cc23a4ceeb042a01dc03f807b202208d47588ed5038e1f1473c8d6f0e9236d23f0c1811e211d2605d8ed501061d2405547df824a518a3e5c6830d5e3ec442947c59df205ec788462588c20b7202ecf1100ba06f473c42e9845233b202ec1b100ba38d40278db50c4a39643e282e91e12146c2b942e982fe35bc02e8e35204e060404587cb0a1a3c4c3ca812318620ba477547cb87fe35bc0d8805d1c6a013c27d8f0b035e049495f862920421f2c8c547c59b6a189472c80b509f637fc08e8c988c4b017471a816f033a27ea02ec1bd1e221f14784851b1e16143c789844f1cf2045c27d86251bfe0354aa787590ed606dc02e87608c4b05a40bf86251cb11f160de8e790186045c27d87c51ade06dc3b590bf25f236d23e2c1bd1cf23c4427d87c502da39623e2c0c324de1dac85f87c51b690ba6174918a8f970f8c7dd8f008f8b3dcc8e746f38cde460c8bd833d0de51ec62f78701287d1ea63f594968f4f17b438890d28f2f108c76045c78bce142c366445f928e259c4c38c951355117600594c287eb117c217845d001612541fa85c70dbe132c0058f528b034d6c7ff4047806e011a11dc00b0cfe3fe4818823b2aa60a242c04685892a14aa2c0c5810d091e4e2b985328f131c149a247858ae614c22f4c5e921fa1e4c130477f809e42b23b8c3cd1f9a1d9e12090ec89334c1c240849908f11d0643187eb10ca1f6444284270bce19841bb91af1fa6454c9a491ab087a088c1d9900c8e3f2c1c9b6470387be1d02377c3390085195e58c8427165d129e217923b2091115e14f89ca86c74e0c1b1440f86c60cc43778aad00860c2c49f920916c61b845b6867b09aa1bb443a872310de200c43887f30852129c2528b5307a612148aa906908ae14140da80d9074a050c20787e50ed10d8e54b83630cae0cdc0218ab686c72a5c32b86ef155a19ec2fe903f10e621bc43b879110463f1c392876706c624943a089ed28661c7c5a543638cae1bbc55687030ee250cc1b147718cf640fc43b872510de3f1c43988230f221dc43b9c70d290d1dc64f889330e810d8e33d903f066a13241b14703955a109433d86ef207e21dc392886f1f8e21c43f9887310461e4432b84fb09a6121422b845b07161d043b88363155a19ec269903f10e21fcc22b838b10de200c38147718b0650cc2638d0313aa4d6c2c289f28ecf2ab433d86ef207e21cc4118a970cae45743b389ca8e0727bc41e87032a811d9e33d903f10de200c19a943309920d8c5a6876716950d8e4378803084a0d8c5ae84d50e1f328c252436390de200c16586c10e1e1d9c124836316bd1c3e43887f309a619ec83487eb16ad195e3778aad0cf61c3c32b8a55207e21cc4378823100619ac3b9915d0ee11dce3878aad0dde195c52a866b0cf640fc43b872510de3f1c401887310461e4444d87410ee3270419c937b00de29345278767994620f23a0c5fd0bbe090c131829f1086424c1a8860b06aa08841d981230fc5195e38786ef155a19ec45c8983008613242638a530672292c5278a4d20be2704378886f04861fbc3fa8fc70cae18bc187470f8dde2ab433593c50cf60adc3a085bb08522d2c263937b117227b43878b5326ea2d3a3a0d3c50cd6199c5a7870f06724dec0218b4b16a617f438fcca322411c3e4f688c72a461ec45a8470387960ffc1fb46f3827a1cfa377c33f27062a5a370c33100dd1b6e0a584f920dd1a461ff91988cbb109c2688d588cb3133c5b34657899e10a48348485236e10fa328c33f16cd072e16081ca849f093c3a04639817226b22decda1051d0c961e48b9f2a6d034606881af0a1a0c942de815527f50c961a984c501a206bc28d850d0c72127424a8483064a2b2c55d8ad922ae2bdc1fc85c72732363448b4325893e127424a85fd0ca21984a2b885d0cae3eb432c886d131a2b4c4e7820f054e0c9466246598cf65074170903e8caf2a74a0e8a9a8ca32aac55f90d7157918e624a8b01158e2b5455b8ae10cc243aa068c573093a034424f89208c4f35e46b48e0e81a31c442b9851b093e18a448d86a921be060c068460da28e4d622dec14b068206a2270c67f09c1074e219821103a515ce0d783738e22189a170c33f15390b7e5518d270d9506be1a980db81b606bc26284c915c506be26480db035e2bfa0e5c1ed05e506be26480db157206bc26480db0ca22c0c26481cb0bba0f3421385fd218224f416f83df15f6276c170867928520924439886f1046200c31c93a7147216f41998665105e2bd216fc4c9154d072e8608d4515ad06be2648ac901b7131406d8ae101b613143288ae50bfa072ca2b885d1f5a2a7419f8c1f207a19ec56f893d1599)) (q (ReplayFast.packedGroup 6 0x1bee2fe84c50cf221b437d949f120d1bee37d80ff227a249a37dc05308bd0e16029893b12fe117c07f402185f200842648385137d008601082f90df64db41c2c9430f7e103c34484cd130a0cf4321896280430be40328021004e01a403582b3014e011c14f84571122132488d83852ad51bee26c936d137d136603280690566225c14f8046881f13643df42f98df626dc032805300a201a417c84c926da1bf217cc6fb136e26e402989951a1a1efc2778025099a26044af89a30e060be4888840e8e0713d43df46fb8f7e13d43df86fb132a26e44b8867b09de2604a57895e8df726e43df84d909ba26044b8941d12bd189627c87be840f1a24029820708bf13341fd42078c2a189402983f707ae081c2c185a12976117a364c985133220f4342c4f512e90096a1f8025004e3fe43388339270907a60f487812229189602983f707ae54cc373833d10c22b4c342461580a61efc26686150c4a1b2437d87132a661a2419e84ef03421d5402983f710c20f2c2e9875d12fe24b43819063221622923aec75d233e12923aec63308521bb48208aac8eab13344c38d31128d1d2692d89768e0719e42ff908310da241c82088fe8d13014c34446fb8e0a189436484068d131d541fb468591ee234c46d9367119d1896312868911d21efc30a86ff0d0a267c2fe84ef12f224d41e6912109ea25aa342c6ff0df61a1237cc83f28d91a1637c87bf09de014c2dc89870bf621844bb894725aa014c028868528d91be633587bf00ca014c02880690df21bf615992828df30ce49bd86f909ea1bf41e6894d2a8225a237ec5fd0dfa21cc1a194b912d11bf62ee80530fb2208c1f4946d01320a5c6d446fb8f7e1bfc20289470df313d41b146898c4a101c30a87128c4b18543df870b0e0a258c4df80532a6626c44cc862512ea014ca9989b10bfe19e44a194ad09ce2612312c5ff00a60fdc1e583d72242261230ac7bf0c2a18941414685852e4a0a312c4cd0e1a1c4431289b70d0a136c4c04685a10621bc42d895e8c4b189426684db130a17fc33c8943209e258a312c5db099a420c43988230bfe1894304829700a601449414625899a420c4378721244619e4033806500d201ac2c1858509b218943428953227a269a342c66f00a63434013806b07023f6a312c89d01fe2292141c707050518563df87070e1a16e41fa89b109b213744bf896f283a255a2dcc05300a245dc4d9452b8dd620fc8ae4497809e06f4a3d43f58d024f9217cc971090a257a141c01f12cd08ee300867f0dfe16e412386f90d0a14ac6e4823b21bd091e33f86ff232503ae24b868927ca466c14190f10d3a1a8c1238fd707fa36cc1b583d901d60be42c48035058a286a141d19b07924174118868927ca513c30a80810d46091c354800b08c2196c3298645088e0fd406780c925fa4d4c14181532032132c17984c31af918562308fe887eb19141fa4497a3364174118868927ca125ca6783fa8b23185417a440786a6101a135c333014a229c80b815104d5015635180548b1319bc8d882e68ac7161462c4545880a40ea28bc24317da0c3a203c3470df5100633493fe8787487c0b58f1e800b17c436280050a890dee1eb814d09de21620afce8702be35ea1adc427079a44aa1a1c4d1100e21cc85884a4850f06bc298426f808e4164739422b8016162210dc3430df907fe8af887b07861a8c93441fb8bfa0cfc381904c82af07fc5b740bd8776143490a409181be0444977862480bf370c02f817b1bb5017e6e1805f1b7230d46d58091017a16446cc409180d23b440608db1008e09d404840bd809e367c08b803900be36e40298dcd00a236bc0278d9f00ce01a418482cb001e46d43a98451043a37543548de080bf013c6cf805f017a055c8da8d9882af07ec6a3803700be014c6e680270436055c13783a9074637846e59203261a36b42a5822a84df017c028804f1b5e367c08c828701b2368c0b38dc2843705d46ed41fb82fa370a05ec02500d20b2c1ad8dad03f602f413c8dc2817b01a4165802506b636b40fd805f00a2013c6d7821b1b3e04640298dcd000e351c01b837b1b3221443af8dc304de011c05e938919da0e8c6f085591b950dee165916e86b70b446cc8dc30302376a02fc05f0596013c6cf80531b9a11546ef84511baa111c17e8067004a01a403584a122de145c6cc8dab05a24a746d68d091b85017e0278d9f00a236bc1ad837b0f46017a1bdc0531b9a37441d28051009e21e46cf84551bbe11446ea8daf043604640038cfd20fa36ac28b88dd080e233a1adc0531b9a013c6cf84511baa01ac033844708aa32c46ef422b80a236bc0e3804f1b3e08ac6cc916f059607a43bc878311e10a1e10d90c681a70d6c01e804d0446018c3d9837b080a034a0b0c04b220501de91f91ce808f36d40238e590ac63be202ec00b0941011e3e28e7913521d143ae804700ba38d2023c0770f8a39e44d48dff023a1d143a893dd0596058402388311dd64b9c75882fb24fe3ffa0b0c7c51cf226a43a1876501160a4c1a380771bfe047406b8b0d028a3be40b08e3503463c4c26784ff09a23c2c0058ad882c337fc3a2875d25c901de3f08ef880bb045c8e9404780ba011c72c81611df101760238e590e920bf42b190de808f011c3a482fd042a1f1473c812300ba35bc03b8f131cf202ec0428037000e) (ReplayFast.packedGroup 6 0x22143ec91af1fc60f9a379c4fb2a5e2f6c2678bc08daf0d8c5be46c989f61a2235bc4c70d130ce42fb871e8d0f19ac9bd46858dfe4672339c32d203d15be33782bf036653f2295c5fd0a550e2e1c593071a6615ba31ec3cd080a51f22f4c2430bd118d62568ac48c4b36842be95488a431374075c39d01d514760ed90928a23144429085250a3a0a1a135c0e322d50046008826a8b1300442c44005802200121bdc01106f50a1e00882868c2b004437945b980221e122cfc0110f25129e00884a6849f004412741af802206ba2b9c0110ae5036e00880da81a3004406842678022099a10cc01104310066008801885cb0044172457f8022167a2bec0111851152600885488adb00446c841e78022079a2afc011114d0c8600883208633004418c450f80222482157c011055d0a9e00882a689ef004470044e78022350a26cc0112121131600894ce895b004449e449780221f0a244c01112f512060088c90883b004448d440f802248ea206c011245d0fd600894fa870b0044206435b8022157a19ac0110dad0c76008880e85f3004434342b3802246ca14ac0110f490a0e008841c82a300440a8421f80223fda103c01120a107a60088fea838f004487241b38022439a04ac0110129057e0088cc48233004469f40838022213a040c0111f4d01ae008906080d3004442c4035802200d2033c0110101019687784050d6d014624481b30a0d013e26994b91ab9008e2ec94da804318f428240118042008c00881bd28cd008e27180218042008c02784c700a2237446988cf11b6468419f89451195013e027802080bf3fbc3744053917205ec021402191de008401183f500ca017c33182b700a62392032c8cb00a2251202fc31d1169014e33c945e8043020c011802100ca014c0288069219a01ac159861d0afa017c03388ee80bf017c465406b8042019403582a90841020e12488ef00be008c1fa88cb00cf22044cd88e480bf00448a8404f8042019403588b90841004600884e30296053400884cd027a008c027805f120e50d44c2405f91960cfc42b82070d09013e0108ded004b22e40b78042802300440d8815d02c600940c98053009e057c7088f651c863d746e280830166035408a845523be02aa012c33d00a601446824011827a008c0108053009e4e1c0a6814b067a0044481890708f224142148849226e17f44868417122500469c3814d027a0084008816f004a13240218dec804b0cf4011802100a6013c46d821f0a3611e4103802480234e1c19e80230022423c43b805f00ce087c4bc898520be50d40e3897e80cf014c632805f211e21a40118053009e04648ee80668233261469e898080cf12b4012405f80be1c3408c405fa11e21dc011802100be25e482f897f038e53747ce80671301071e02884d320ba25a202fd08f10ee0144256805f09a225ac82e905f131d017e84788770f5e4154a834011a70e0cf4011802100ca0144027806b03d2017c10f81c705063b847268dd71d32045c0088f0d0c3e1082141c02309a252f4880921b1155071e01180210ce64db488d8fb3038e134488088aa838f014c028804f00d23b847268dd71f063a647658117016a00ec0e3801125c63c347cd861d0871087e19e885713321cfc4b141e9804601448808843114a222419a8333130a18d476c897d03d2499202fc4fb043e013c02f8e9d1c9e02d408b84f6843f008c0108053009e149c23c8207004a440442188a3066a221a103c67b229d009642b89748047008c1418207004a267c0118021009e01aca5e821f130e37b44a386190e1626fc92d89770d0612044b383790e1226aa10fd53f040f008c012821f0e1626fc4cf894709de13d43a4898680cf014c02886190af9009601187070e0a0084aa186f500cd008e01194790049019e028806905260a541248438804b008c01284c9290e446c9b688c513563ecc44b81e3250a225c032806913720acc68540258042008c03385150a1e137c012897680cf26fc03389670046013c24b81a7130e04f4a698946823352f4a504067837a008a013c5e306b5008ea5d8022804b014c02787aa8047267c01389670046081c4bb402392ce267c0118987004a26fc03389ab0e12251a033c025137e009c033858312ce19840298f85009e393c0288ee300be0be47cb86a90b721684797856d13720464008904685f3120c27a877e80cf014c028857f11aa26ca013c023099600960118987133e00841ff805300a2009c03589471bda0e044b383cd0bde50fc01289ab292a0ddc89687cf1dba3dc44bb856b20ba26ca011c0670046009c035953f09ce087c17c89bf0bde131ca1f838112ce54ec082942285f300844a3953f09ce25dc266899f07fe259c42f905a843f37b40104207890a54ec7cb40218c4a185410382f9043e1364124825b0042017c0298d0d0f7e0fc426693d1128e261c2ee8c31195e21842148976843f103c0108615040e189417c8385043e014c3df83f70d1213341e5833d29ba21bc4018fe10d91087e30a82070c4a0be43df8689099a0cf410f440f80a63a9a1c2c20700ca014c02880690df90086103806500a6014403486fd0c2a081c3128021070a103c37d43858c2a081c31282f900420e140de949f0a7214d448184cd067e087a1c2c4c5070a1bee029894712ce261c22f915a870b131437d83f50709))) (q (q (ReplayFast.packedGroup 6 0xa9c8c842818cca428c21e41ff8bee01bc00f94332436132407181b903b607e412281ff0501091656082a515b60f34a64824483ff10140ff4281803e17dc90d84c92866038c9bc81b903f20bb4a1f806f0d821a3c2a1842305020a9414285dd15b60f342e090788503007c0fc80e3286601bc0ff81f5090a2b34a6f8b27177a0cfc14041f580de177400f81ed286619bc19c86c103ea2afa142cac1054a0ddc1428bc4854b0d8c5b8428586ee0f34122cbe5297e2eba0ffcaab06c612145ad41f5a0f232bc8368099102a14240d8842d00a906e600f833920060b0c160805481db05fc80140e386721a1202ac06b2319007ea4f83390d0a007c0ff833900aa13249b6952529b22e3202ac01f03fe01bc3008689098e29f40dc8bd506723fe4338806f0c021a242638bcd16ce09242028abf0d8246341e3848f03de01ac0718bad090a01547a040e3888e1a0c076830301c6396c71c8e0701ee51fc6de41b9849201bc3008689098e2afc53e8669179a2d9c20283390bee0f9c3f690fb175a46341e587cf048a160c8cd8bd8803f07fc19c8685159606e419c8685233a1c3425181ff00de525400f8a8714b22a341e6840529be091453484ad1521007e19c8685037207fca4a85f7049201bc142801f16262d142ee840507ce01e40fa87b90fda0a5c1c5428583720ce42fb8249050a09fc17d828e850b17dc19c806f03fe46743868e7d0d0a06e41528abb052e109c124806f067217dc2ee83d101320a140ed807915ed0f4620285dd079a32bc1e883e9099e160c3ed884728da17ec56c919b15f90a9615b9495084e092435e825b17ca2dc429d877106ee0f343f688070eee10f422184ab1f4a19dc226813d099a2ed41b281f5054a117c1428eb902f20b440d38d951e2d117e5f2837703b6450c169cc311b7507d6124919104fe02640ed9142837307fc0dc8339233a1c343428aee83730ce4342919d0e1a07fc0378601037229649f08339233a1c348c683c7049217dc73e806f0c02096c2478dbd186235d40bc935f1d020a3c347858f1ffd06e603784050bba139421381f5067217dc73e82490d0a467438681ff231a0f1c169845f050a06e40f7806a88bf128c04c817902da32bc2668a69034e2f74a52810d054e3a02169c339233a1c348c683c700de10142ee83cd084e09242fb8e7d0d0a128c30086c10cd2123c0ed81ef00d606e404c935f02f20fa46578e810fae133417e868f0d4a12e43cd82d321ee12646a741b986724674386866b231a0f1c03784050bba0f342fb86c1232206e487b836d260e0f943e9906d08be3e920dcc5a30d160a9c0dc842c878f01bc30083390bee0f1a272c3390bee0924342919d0e1a07fc037860114ca46341ec84e5078f2c4487b8b05078e4642272c3390d0a46743868b9300de2aac20285dd079a17dc73e860104b6123c6de81ef18620fa46ba87d326be05e48368e8121de1a3c35381e9170d123e19c85f71cfa467481b82850d4a05fc75d442d81c603b40c243d1879a10142e193cc87171014a6f802722a613fc272401f867217dc3428b21167e007c37142458b0a1f3a00ec5dd0bfa44842688405234200720ffc1ff067e0f44343838b06724674386806f0bfa096c8c683cb2242123c1228aab15821774268801d8de254247ea842d0039091619f8427048a12a62688fa90de1123e19f8363157a4684567442da0aa1f6c09283b5091e06d4254925702e305c43fc43d1867201bc8ce870d03fe1a1c1c583d10bfa0f3489084051582109c5678245867e12b45188d6715d219a412243d1867246743868aab084e46341e5860f09a22ac21c5caaf157e0ce42fb806f0bfa17741c584052a820f4443987d9104651b414b91910132328c1f443d1867e417c56684ad15bd0e2e19c919d0e1a2b6a122c6790b7507fe3438a9d067217dc8ce870d00de17f40ff8aab15820f342ee840506861f6441183e928da026414b919083ff07fc1c5806f0bfa09142568aa287170ce42fb919d0e1a01bc2fe8363079a3e948908807164a1dc431e8b26848b109c29e86792106413c438886f11f223f451e914510060ae415d918907a212920ffc3390bee4674386868700de17f426684d10aee29145608b0b0cae19a41e684ad154614f433c8245167207fc415947d07164fda0ffc6bb03fd091633c853d0cd21aec3b881ff9ace1dda037c33900de17dc12286ef06721bdc8ce86b7293e2f245b683cd17de2e4459d8383085a2a0c28384cd2a5e1a0c0ff8be1095a178c57c905f28521d9c4394507a6ce19e433d8be7095a2ec2216c4270cd20adc9e285bb176219e42568be686ff18fc1f9847c848b1bbc1224281970246845de424586721a1419c86c10d921bec37a86fd15562e8421686f120d6415443794551f8e108c8b38637048a16c42e68ff90d06527c58e940d14c20a048af93b302fe040c5c1837f054d10b619e833f212e2c72122c3cd174225744ac86bd28aa12a42118633085610b409e8507090613d4a358af9210617fc4398833011a4fac58e82451b821c643a180ae8a0f141c2568b9a8a0f13d409e8ba1210617fc43a805f0e460ffc28381b1034e0fec2348f4a8dfb2c0437a84270df61bf438186f120aa1c3a381c33d067e425c58746fda3420cf419f909715491bd627d86f48df713ec58084d10deb1adc57043e786ee) (ReplayFast.packedGroup 6 0x1f1c5b28ff1062a05040c68555039a0dc438a418d8ad2082a04fc09b013d056612182b703c617943338ce11ed6050404f409b810a0f4c0fc4041831a2b2c21380170392199c29d86bd079a178c1bb82bb09f60ae40f180411846450ca648029103e209c01b809b099a120c3ed87ef07ca0b0c1ff81d5059e07941ff891f02b2090c3018836859f16340ac41e59846209c3f7915301ea199c16185e3079a0ddc3ed83e5084e078c01483b52286026c89c8085006e48c403187630fce104430281e511f507565a489bd056e0754488844d263d0ae656583770bc60f3400b81c90cce224c44a82cf057228aa167c18d0392005c56582bb0cce19ac38684c9250a28a40de8585048a289c266864a85770b3c51082bb05f6128c5078d7116c10bee33585830d06466c51385851452010c38582d380161aaa167c5e303c601e40ff8b3e831b063455d42bb940a28ac3848a208403178c36694d310ca218c09e87d90fd603c20c6cacb002e07240c68893112a0bb45158201112a224c1bb85e3079a199c2a593a722723f9c403880503c20ed43ec87eb07d60f9416180bf0e5242e404e8087008a3f34aae4201831a072400b8893112a0bb451583310bc6152c09e923704020aec03c91ed1d790aee449889505da28ac1988377084e178c1e685830cce152c29d86bd05760fac3eb87d30fd641b48a9843d1f4a0b3c2669145089219dc50783650b4a3ce46b98a2102f213fc73f42bb912622541768a2b06620ddc2f183cd0cce152c29d86bd0576009c1f287d70fa61fac83691531f4a0b3c2669145089219dc507836505a50aee04281e10616199c1d980bf013a1ce439a872d0ec60c0407b82c30fe21e7c16a82bb02850bb61bb85e3079a199c15cc6cd29a6219443188850fb21fac8d783eb26920b0c0f08085076602fc86c418d8bc6072402081e3184601e489c9143104e04f404c87ef22a603cc5818331031a132457741df80221b345bf40179576077c0e486670a761af41e68acb084e449c1bb914b192a3f4c3e78c2f103e209c202906d0fde4e9c8a9808501ea53dc176844b089a0d7c3ba82b70572005c4ce89bd0dc2247a176cacb0392077c2138c95185e199c1e687cf080a0ec47e988270fde0b0c153c49127821fda142c4dd037a0a1a0fac4dd0a4249d20efcacb03be2aea029c70b1172010c02981812939077e21381c90cce14ec35e83cd229632547e98c2f0f9e207c41383b109fa41b43f793a722a60b0c04280f503be1ff43b48491089a55f40a1415982b214ba0f2c2430285077e05f87e5082107262a58a591186230453283cd06ee525421381f509f60a9c26681c922963f4c61787cf017e207c413848307620ffc83687ef274e454c161808527ba1d4c3f2873b20fa027410a825b03be080c208825b042a180414d828729823abc9308ea8839329640fa8a650392152ca4a88650bc6416c1428a948393160c53285e306ee0f3444287d9235e0f948d58223017e0ecc0f2808704ba481c0e441e594ca0ddc2f187d923560f341f280bf07fe13ec2a594951182230c7e68a930e6e079454a87a90587109c1bb9153024210f2153c5e314ca0ddc1e688c111863e9464a91112992201c40290550b06088c1da87d90fd6219c1f291ab22a60ffc05f81210e521dec0e48fcd152607944dd8a9483cb05642f786208393072412e81e483eb299452c8a8703ea120c24282a714e213343418c9529be160c549915b152a19ac38586aa83eb296454384270a9652540138c2f07fe07d42c1870915262a542f7870b0c410a9e52c8a65150e152ca4a8377079a120c2428a710d060a9c27e87090aa22a542c1866b23361aac548870b0b0a2a4a153c54b150e29942428a710d060d9452c837709463ddca6f84cb15261c2c7bd428594ca0ddc1e684c91b1606f412284cd1f4a444440384830fb24f5c29c42458a6614d424183ff004d07fe12182b706ee308c47d8911103e0d24a1541f9884e090c15b83150f5e415425541f5950e101452c401d879a00720f6c5fd079a18f41a14101867a44da00fc513003d038e20d855e80ab107420d93ab203616f200fc50d0ae500462fb8339003e486c008817f01c6040402a41b995ce515456e40e384964eb2037c4ad1569004619c801f00220bc40f690c300a9017e8cd8ab480231b0400f85f7287e06e40f681f905da004405181c70a85004607185f7003e486c264943300be00441b18b5b0cb20a92008c06f003e50cc07181b903f217dc90d84c900be2e9c2ec81db00222bbc0fa8abf099e2e1a0fad48500f200a42428bac8023007ca1980e30bee486c264805f26f206e40fc8ba703b60ce403786c10bfa0df40fa8ac1067e46bc183881f00223eb410441f589a61344566405f803e06e40fc81db00de17dc90d84c901c650cc12281ff050a141440b881510063eb415381f50bfa017ca5c863320f22b320fac2a70bee01bc00f94332436132407181b903b607e412281ff050a141440b8803103222140fa42c1957e43bc5c341f5803e06e40fc82ed03b617dca1f80e328661b043478543084607d483c93ee854f17dc037801f2866486c26480e3067206e40ed81f9048a07fc14285051032208c3608363060e2ddc00885d929b62dea142c5f700de007ca19921b0992038c30081b903b607e4122840506c64f82008c3950022)) (q (ReplayFast.packedGroup 6 0x3a140008f590d52087c86e4001878a013409780071d0a33ec0318f1b012200647078047044e4ca400090bf0156370a031c229009a001c7428063069e1f4477c8391019e56142b58eda825b001c742812d02c3397c5868dc2825b001c7428dc31ea605a40b68626824f33ec01c803b0466383a08fc0071d0a04b4707811d01f2047c29b84691e7e3d1c22380071d0a03e47ab81270ed61f24995819f260504b608f8f4701f2001c29b84691e7e0e94026846108d63a14061853509f633ec06f82dd204e05fc78d82e31af2048c75f803703c1047e00380f9023e167a091c12f000e3a1467d8123023a3c6c0488e0e823f146c7a94077a3c63d1a036c0c3076201b200ac3bf24d1001e0c88e5f002a3d3c07c8f57000e370c0ee8e0f007204847a980771e8e04ac70780d71e9e048407d8751025a047c6bc412ba8322c4498383fc823f1d1497c40b9a60e3cfa03bc4fd076202e48e781790e8a1d2c6bc872d0fce30c410a841104b60a6c30094c11df100560de8221078a42a40c88e5f02c211ac23484470256077c6e1808b019a0f1479f80f300ee011c05b80ab002a1d141d487511eb215f411b8f1b25ce3afa03bcf3f0472125c6d3958502324a447ac8edb1a3628d200ac0391b86022c10a804d015601dc3a280150e5a047c78d823d045e3d643c58eda8443064472f816108d23cfc2238f47074a370c05c923d00ee067e79d8359262d05c60bc8d7882c303e476f412d82f23d4a07cc19901f103f6983941881f33a140fc80fd01f23d3c871820b0442067c0d18e5f1e6e04b409280071b860d3477c823902e2033c10f887f1e763d641dc803d239e1d140b087df1db6088c2c08ebe81f3067c72f812f1d0a370c1268e0f023a035c11081a31e6e0d3477c80191e8e49143a2875101f20b2c88440fd81fa3a140cf8e5f1b862c3408e81291c1d093609480fd9d0a07e4223846508e211cc7a78f3f024a01341d3824d1c1e00e41328f1b050209b407e848d0ff20bfc96642819e9e0e9c0268e85024a13ec87190df1e36383c01c8f4f160a033c7ac82290e56469c40694192816559c2a586010b2509b641c941884cb093470784651e9e11c479f83a71d0a111c0fc819f0346397c79b806d01ae0d348718ef902e250648ff424d88e611b467d80df05ba0882119cebf05c6409a110c1a3178d082e1d384ff1e7e0fcc7ab420781b201240619232840306bc29941f9816a370a084ce851e36048c01c871d0eb204bc72080d51c823a1478d8123021107960f285151e8e0ecc3548f5883cb04e425084630d523cfc1d48f5883c3088498d41df9c1e07760ba8f5283ab3d1c7a981cd02c6397a0e6c747248a370a0e4c60122c904661198118812709b4049418d878a14a48ed417184720efc067887e82b70f1490741598ab200cc90141278186119a07bc027173103d636e911b0bee275206dc15b040d027e81e8c770dd1027615f861481371a0cab24087892a0a1a001c0c3000501c606c9482808310dc01a402991e6090c15b84270a761af414c829d00522444038837506e21e743cc809f0f223fc43ba80f71aca0c540ac809b027e1ce43c380f480530a7414c88f30bca0d241809255013e1eb41ba9334804f2b2c00bc04100222c0c0208027157607242138029274e04f4886864f056a191c7d2866706ee005c043843d0906499c19785830a964fa4355870913760e64175844d071208043a08f390a4a2672043c32f049a00441bb85e3079a160c3f687e90fd622143ec90ed20da218c8d791ab0be24e9c0ed8099027a09f48868fbd0c9e0a242bd80870b0a2c02043d05b17f9009e55d81c9008200440138b49002e247412d891f05d900a62a5905510ce171a013c041002e072433380290a9a009c42e81df004e21743f487d3002e00a42a781c903c2153401d82b70082096c333854b079a171c565842723560b0c21e83e5017e0ed406d872921724b7404e80872129036e00889bc804f2b2c0e48017008200a455d83cd20da153c0ee854d00760adc12d86670a9614ec35e84271f4a4e9c3ba813f028205c406d8453089a14fc013843d0fda1fac3ec88632356171c05f92dd137a4f3a06dc1710392005c0208029157641b49d38141027e0adc333853b0d7a109c3ba83cd0a9e07742a6803b04b6152c06d8027087a0ecc3f687eb0fb2218c8d585c7017e4b744de87390f7a1c6c29f85670721036e0e48017056e00a42a6854f00822aec8368fa50cce14ec35e84270eea05c433b93a7028213341e6825b0b06152c2518483024e0f943eb87dd0fb21fac392886522a6171c07982d117860d9406d84cb17e2382c27f8d2b233605dc1ab938f054635fa06dc1bd2956036c5d18244824f005c1da81c9056e199c0c680f70586049c3f8879f05a9063627e82a682e3004402040299576063401485bf0b62072415b804104b6199c565853b0d7a109c1bb8079227246bc8a194c90eea0a04413844d0fb61fbc1f282c3017e05c46c240298052109c565402983920adc333853b0d7a06340148774831b010440f818d235e2b2a0c6cc9f00222dfa014cabb002e14ec35e83cd0bc620dc565837700f246bc8a194c90052209c1da844d0fb60f9405f8603051901060208aba81eb1c6c0c68730813f090c15b81e30bca109c333872d0e3a1ce43c1815901ea027c132878f0f1a) (q (ReplayFast.packedGroup 6 0xcfc55084ad128a40d47b6903882e317f482f903d15e219ec2568ad082db00444ea83df27062a8203fcab302e2426c42e8fad20da13ec0b68add037249ec268842315a2420c27a807f15e105c63308ac282db053484d88670e463f3c5618ad109a61a447ee40d5892a03520b1c1150071058611c93008073012401c8ccc82b305cc000415790c621c48a041318c1a0e22096cb8d2a9603da095c5110e25049e3408ffe824705a4190411f896a132a070c13101c104660d78538822f009c5bb410b837a0dca084c2af28b503f6a558711093e1274286851b0a1e18a42cc891681f7034429a40f98b0a410a075c67b085244fc42e86d10b5a16bc89040df873a03ac9ae40d5837a034e26f82008187146c29181ae817b0adc20040bb8676000205cceff1e460d3c74540b58c8e2e2a059c683093102c61858d148127195418c40918b92024a043d4ab010d01e62f1807880ff03ac93a40778d7a1022030c503040501360a38149006900de10b86470c9e125c356400f8c92194c23d40038d06002c3574001800202440008f5302f235e40598dc28003003c7a780011c82000c70780d5006e370c02690e31ea6018424281791af24b4c4704061800239040018e0f01aa045407d800f009a1d4c01b81d521c501366e1800f1e9e000472080031c1e01340308f3f08a202c2030c00f000239040018e0f07e631c409591fc809b00dc0078f4f0006383c0008e41090e122c8fe4037801e3d3c0268f3f074e000c70780370002390406a8760809b003c001803701fa0004720800323fa383a01bc00f1e9e000472080031c1e03540248c7108a23cfc01b804d243a0fcc7a3404d800239040018e0f01aa045401b80fb0eae1ffc0078f4f00c2124a01bc00f1e9e000472084511e7e111c001804d2831003e003800f1d0a07e427d80011c82000c7078115036e1dac3ac92e4801f06f4003c007000239040018e0f006e01fc1e083bb07923cfc7a992e51eb23d1c0008e410006383c08a80390eb61d7c3a78077043a30741748edb1d7e3c6c0e7800f0596055a03bc0c3017e05c47424037800e3d1c0008e410006383c06a8115006e476c223810b0ebe02d403b91b4816b000472080031c1e045401c804901061aa40238f59018a0ecc2f040778596000472080031c1e045401c80491e36346c08c8047018a089483e932707663cec0ac8f58806f3d4c01b8e5f1d0a05b46bc8077016a3bb40d08f36816b001c7a380011c82000c70780d5022a04e4ac581e5017a111c79f810b0ebe18e46e14077800e3d1c0018e0f1eae14046b48dc2806f000c09e81850006383c0038f470002390406a8115006e111c08581cd0ebd00de0018e0f00023904ac591b721be0b2c1388d1a800f000472080031c1e04540038e5f006e370c05a9310806f001c72f8f53000239040018e0f01aa045474281791af20634223810b0ebe1d1c6e180b3239d001e0038f1d1ea5001e0038447000239040018e0f01aa045499e816d1af2370c969810a800f001c0ca83c50942562c01b8f59160a437a01bcf1b1d0a07e40018e0f00023904024822902120ea405c40079ea605b46bc8f5702c6001c79f83611e7605b46bc8e8501760f140ad958b1e3600dc7ac8063869e2c1402340379e36000c70780011c8201241d782290211001e74280bb000239041e280031c1e035408a803908aa4aec3af958b1e36437c1748b051eb1000e0ee80630006007c7a940039d0a018c00380031cbe3d4c0bf8d7900ee3d3c871820b0002390401b845101730fcc79f4037810a02ec01b80011c82045c0248def23e61d6c3af84a3217241f496f825b0532132c77c8043210d01de05d800125b63902003c063000e14347a94007826600047208e85022e001c7a9816902fe397c6bc80bb0f4206dc223876d260a056c85c8f3b1e423d1a003cf531d0a07e409980630002390408b8cfb02d202f472f8f3f00ee1284982815b07420f2479d8f471eb200f40698ebf000e3c6c114820680ef3a140008e4102d2397c0318133017a3cfc08b84471bde1d7c0bf87cd1af202148f984a309963fe4a008d011e75018e74280011c823d5c03184fb0a0213fc7a38f531e9e0f140b481330942397c2238b951b85018e7428f53000239040b48e5f02fe35e405d92da800f0eac8e8400382d23d4a000c001025202e470780071d0a018c7a7812500ee000c6e194370e2e408a05cc007012307e4742406380ee000400380631d0901de00080071d0a03e403b8f56800700040038e8501f23d5c00180778a0213fc7a38f531e9e04bc0ad4003800e3a140018f4f0002018e773812302c1000e0038e85024a120c00080f91eae04a4a0c804d1e7e0e9c225889f0fee1ff43e487e507220e341ac91e300063d1a026cfab1f62150494a939e800333ec000804d1e7e11d4237806300ee506481380df0cde0b74357407781f23d5c0038e8500023d3c27f811f1581018e05c804d800e3a140008f4f024a03e47ab84ff088e0e9c24887f70f9234041c68f3b06b201dc22380011e9e0e9c0038e85024a03e47ab84ff09221fdc3e48391071a0d646808f3b0ffa1f94001c0c3000610442c5930f1eb100062348f3f08c211ac08f8447000e3a1407c8f57024e048c09685011e8e3d4c0fc800107520e8c7ac8f3b0d3a155c36f84cb029a535a000c12f000e) (ReplayFast.packedGroup 6 0x2433d84d3088e0cfc376886f100602f4214907906c502f633d84d3067e1bb443887eb088e3f7c05e85ef0e1650fc1b1824514e902f605e867b09a60cfc37688710fd6111c7ef8bd106c6091687d8abe817b111c7ef8abf14a20d8a010c0090cf6134c35d80111fbe008405e82b7067e18c4376886f1f8e548c4ea900b08522afa05ec009004202f49c18fdf157e05b61e694bf224217fc098caa313062a9205ec44706c5008622383631a9a1094242867b09a6004452880bd0cd2444432e8ffb26ce413c010913f13aa0d341f083e30b6e11fa05ec0111fbe02f40228a150c362f4205ec0111fbe278c30d8b308013111c0088fdf01aa2b0414386f7048a0a9c14e8601008a04c41528009017a28445e281ff165d02f622380d515820a1c37b8245054e0a74300804502621c2c152800913061aec26a952d02da201459c80bd17bd00260088fdf01aa22a44e28a7314fe29a40048a44853b111c14e84471fbe035415282af05462f22157c01101aa54b44fe8807143a172c5f042a79fbe03545e6802717c9091637b828701aa2b041128245088e0354543829d853a0d8a122c0d51582089422382a50536091415382a327062cfa153c0d527062cea151cfdf01aa27f456d429d9fbe03545418a7313fa2a1a14dc01128810916334844701aa3f7c5d280110d7e0adc6a68a2117d6090c29e867d0eee2fbc2ef82448533035454f41318022035416b401380261574098943907010a1e37b80d5050e2bba146c0d515dd091606a801114420a7c3c888232126529c2c18597048a1822143c0d5088e0a94560828713fa3f7c0088a1107be19cc597428781aa111c152833700862b047ef8bc917de135433d80d517de3f7c5e49367067a46141c142818966103a138cf631ed213fc7444265825e13aa06dc0db284109162fd8bea84070b8457240f98cf203e2044c29f0bbe17f412182630a560f7c3da925f26ea02242c683510e7a0d520a2c6f704b60b2c06a82450d7e090c03f911b1ff2131c0bd816f0306060413285df053e011c463908704062aec2028dd11cca355470e92f90116035c3a18765028a0f3457e826f8bf64cfc37c4203853e19ac1ef820306c609b617e800284cb096c1658265067e548c847887720be1d32132cff90be60adc335825b05962e845be8bdb118e19a457c82651782000c27a92af17b9099629e957e848b1bdc12d8245053e00040238aa101aa421c88d817b02de060c0c08265080a2c4c1b18f07001613d469c42659aaa38747329449010a035c970424585962d1c5878b412236131c58e8b3309a23e9482a88c710ea54f211ec6ff04b60b2c14f8229808e3e8c884823a8447088c77741538e16010c2f7866b0d06002c0a98dbf0d55089600880d500861c2c2d0811303d6002c91383c11bb108865c78872804716147e9881d0045080e19f86d281eb115c02340d58e1a51e4a4482210ee603d408b870d250a03541b1416d884e19ac7d2913b2992201433b81e316ca081a07ac4c9045208f41108773291203d4013816d177903d638694a10bee1dcc110948901ea27f437081bd04060f7c14f8a4129962c9a101c9fd13aa27843328245067e133432140f58e1a1dcc11094890dc252842fb88b90cd603d45238a6d138e2a2445d88b70486135488340f5844a109c33d952d100e20144058885211e03d46118b65040503d607a9523168108a63868229049b52ac06a423da9561c3406a42298ee608845659383079a1c3411484cd003e528445c85f7047a093419f83df0486459c53093232819093658e94bf162908f650094bf13f108ce19f840284532b2c11482210ee64e0ca44870d002213247ce84d5162a27e45c0872714b508a638684c9037a3a72112cbb9165207fc5054223a502498c5c442218e1a12f411086e1166e52245ea870d0022521c0de8a1914fa078c393928517b60a7c13742218dc21c34a438221250a522438684bd0e1a03541b18011157e0cfc11283df17a2088c53c4225867e270c9e28a06844707fc9ba8b6284432a7438684bc843b17fc2fe8d511735085614f85fd10e621dc4118725283e4f9c8ae420b8a561bac1ef87b5107e0d541a893d9283d081e00889c8840700444f34201895a2ca20fcc33f183507be0f793370c8e48d20f2c255006907861e684270cc221f4366813d10ca218c3ec87eb07d21df421f41dfa9761bfc20341dd8d06129a0eac1492769073e1fa84be839b1a9c29a403980ce0c241d082cb007106e633782d905cd06de3008286833f084401a412382ce048a0bfc4ff1d1905ce0f1807882e3043c273829108d211d412a81e8815b2a7454f84d1155101fe04f8af300fe2bd40b68ad1015a2bdc38084f2815b05b4568809f15e602b4a558ae6815b01fc57a816d15a251cc56e809f15e613444c18af1156602b4561407f82e22bdc0b68ad1013e2bcca55807e82e305b49028ad080ff01fc573416d82e22bd40b694b300fe2bda0b8c09f15e6260c578867d0a7a22e438585ef02da50fc2638045158628cc56e8ab3154219a415b911282db2b9c0b68add013e2bcc0b884e115ed05c604f8af302e24a1457a4171a83a2b0a0b6d38115cd027e04f94b315ed027e561816d15ea027c42e94d482db05b4559409f8bfa3eb40b8833d067e2a840b98add0f82027c33d8ad082e73eb4a258ad102e2))))) (q (q (q (ReplayFast.packedGroup 6 0x81a012d1a113950086009801113b9004e00980210dee2b2a010c009002600940108fdf157e134402980791fbe2afc19f876f067e090c7ef8abf061e18ec4da8aaa80f34e0c58e8b15147e260c341866b00861c2c1128aa300162c6c84182210d55014e0098025066e010c563402984860cfc4da906b0c7647a2012c013004217f47ef8abf15560f3420281310685008600980d51581004e0098009270600843858fdf0bde50fc45c8225284e010c0c08025130600a45268a4314ee299c53a85eb06ee090c279800b14fa0cfca1480531cc2385c1e78992805319ac014807903fe23cc55685830d060b4a03ccfdf0dee2f540fc8bce805319ac0088fdf0d822c245918b3106ee1a0c0f182231d89008600980bd00264e0c7ef8a9d00264e0c010800900523f7c03c86ff26de08f4000833714cd01e61ef8fdf15c900a67ef8aad16124dbc1218b670ca217f429586eb0112160c3c68b5f0a3a40da010cfdf01aa2d745978bc907be1bdc5e64013802600840148079013a027c0728683115a2c0414f8afd080a17ac1e686bd0bf6158c137860b0482090c42088030faa4e9c1f483e5027a02641b68101065a45ca080c6c1168a4fcc1b5911d03e2071c2c440e58bd60f3435e8009177e0cdc0218bc1053e09bc120824329fa2cb204fc09d005219bc0108013079a109c00486ff0cfe1ec4a1f85f31f821334252913b100e208c9b78bb7177217ec2a2409d802600840148079001252cc2568ad880f3002403c809f084e515482a887509a202744568d5c813b260c04e409f89a2537c04f409d95aa466c2c18c9500fd01e6213945520aa21d4268866f0be607b4a1f90830e16354457c40298042004c213802909a2515482a887500f205cc03f908303da05b203cc0210052004c03c807f044a07b451b4079884e515440287eb100e20ac3ec84d10dce1994a6f837700f24f6c12e91071176260c45940298052004c004809d01ca04049b78a6c820319fc37f88af044a13cc53540e5854a0894549409d802600840b9809d044a01fa04ec0290dee2c02014c029013a009c04f409d853e180400886ff045100a601485f30c020354008829f0dfe564c0238dc91f46442412340298042004c14f85eb079a1af414d8afd04de090c9c18aa88043035437b8aef0026027437b81010012039401483310042035434181eb1ace19a42f583cd084e01fc06a8011044a50f414c831117cd00a60098323005107ae06a8a7f150e089454183df27060a62080d38301aa2a7c0ff8a3081cb0354567409d866e004c37b828d276200a606a804315d6008606a83df153d004e06a8ab1002628b401488ad066e2aec268802100122ab427a8a971b822adc032d1f104c500a6004936f155900861988009155a004c01487bb00ca008452c40658d060274516404f827a0402014c00901aa2ab40098a4f0043052c18e4013a70619a41658009155a109c0088a97056e008401480130dee19ac34180430e16002c0f58117009e08cc5b94013856e19a4213801316f2013c37b8b7c809f134407240138486004422b85df002608f402781db04c21e347f895231575013e55d807f292214aa014c021152e19a416580d5084e1af45b5802916d208945b6804f03b640dc2c1852b0dee2dc2027c01108ae0354a23853d04860adc7d7826105fa1e3c11d884d0cf22dc2014c0d5125e24cc3358021152e090c15b866900122ab42a585e503c623cc0148faf0b06545417e8b6d08ba010a010ca9700122ab41658021053601fa010d3c911e5004e165823d26ea0cfc013400980120084122804f2966019416580270025019616580650dee08945bb40658dee260c00986bd21de2014165822517ea01145a282b708022e62027c2450012008400986f7053a0a9c0278bf900ca2b2a027c00900420a9c37b8011048a277400990ef100e2c0414f804e854f002401082450dee0a74165811700250a7655d801321de201c00885d5079a2c043c887d905960044202947d07ca16dc2fd836d2882289c28e93f2848b0a7400480210026091411294b3054b009c546424580120084122829d00261bdc52c806515250a76a59829c80cb12142678064854748b41fb429d80420024122833700860a7400984850852133c22380110a0a206440b8823100641e441e89f70dae16d4a0f429d81aa4f82143d445162509160108144843b52cc5324145a9662b2a027c791104642dc2db946c8027013c00980111fbe1c2c37f8bdb14322d9c5ea8405157e43ec89687ed0b6a04c6411941e809f1bdc0098fdf0262013c53e4131866e0002027cfdf17aa2d9c0088a1901aa0b2c0f1804f17b6101414f8047210e4164764404f9fbe004450c8bd5008a2cdc0ff8aca802700447ef854b009e0c2c00982cb02621bdc50c82250289004e223804f0616004c098cfdf0dfe2b92009c5f300223f7c360943f14fa19fc009404fa7063f7ca598b36804300240108131009e3f7c55f844706c629441128ae082db089414d8af8809f111c112829b06c6013c7f690ee82630084004844706c60cdc33885f31fbe010c0988abf043a435a098c44706c619ec269842514a204c483c91a120aa0cfc43a94f502d904c619b8043017b3f7c5704021a70600242698021017a52e48418130817b111c7ef887110de1fac401836300fe43bc12240218042) (ReplayFast.packedGroup 6 0x38e0de802081b31a042ce91250d5503160f18c311b1d030626a80ea817f19b40548113117e168486883c10d5a1e9c8a382da816f21bc8ea908b1f95025626884d3049d02064018721061901e61e68bf7065101c6358800d0d5501b630082bb0001014e363814b04ca069a01ec03d036213d4311403d807a3a7401d810700a6032c27a898880a700ec08d8447008e014c2be8f8f09fa03147ce81951bb6478473640538076041c82b8f2f03363e4201ec03b020e1a0c22386b30d5619bc23e863f1f623a740ca8053023601247cf8f791bb639b402383b5007a02dc06c822721f1014e09a91088077014c03c8e4f021a043c74e803b1e5e041412c8e4f088e068c0ce87cb00e100ee03c8e9d1f2e04940298e4f021a111c94c92ff22123ee47678ee3008e3e7c01d804b0182364c31181a32a71014e03c86831c9e043433786ab1f2e3a74092806d00a6087c06480471b1e376c1a68f670346188c992406d9d3a3e5c223954500da3e3a03cce4f021e04340cc819100f2111c7cb8f9d1cda376c7c784fd248a1d140ac90c51c4204846c240798d06111c0668053020a01a4322866d08ee0edc038cf971cda388406b8f7928460eb48ff40698d5e15f435540538cde15fc88f86ae808b035c60b93dc80870ccca2c9002801b13bc0064041882a038a006c0430d361a3c362814d052a107c2a3800d034d00e636280410b11003601c800d0ba6010c0a6817b02ea13bc14a900303a209540344039801a174c2e4814d0669003600693f500861a3c01c84b7081d00e626d84f10576066c362859105210036021868f0502011402980430d1e0a0429280390d1e010c1408045001a4d8a022c6c5280e164400440398d8a0b340ef82ba801b1a9434d868f008605ec3628175085e151c25a86a7060a0c1c16584a3081a06ec0bc83a100f202040228095001a01c47a68e091e82089c0628038801b379c713800d1aad01c62278071236a37aa04acef11caa01c47184045808a13f404a8ef0808b3d040228e38812b01e406284fd1e9a38ec70482270071020671f8d771eaa383477a8f45017e089c0b14043812a010c0a6865b20cd010e34d868f012a1b140218543062e1f042a3814d010205ec0d24009801204aa08fc009023d04b6004812c8137002404d42d58012552a169c009261102c600480b085a300245ba42cf80124762163c00921950b0e00490c08577002438942b980122f8a159c00917f50abe00488ea854f002457d42a580122a9a14ec00915c50a6e0048ad6853300244b9428d80122f2a137c009165509ae0048a4884c7002448c42618012245212ec0091669093e0048baa848f00245eb424580122bb211ec009150908ee0048be8846700245f8423180122c0a114c009167908960048bb2844700245a4422180122bfa103c00916fd07fe0048a2a83eb002419d41f1801228e20f6c009152907ae0048a6e83cf002453d41e580122a3a0f1c009099507660048ab883a7002452b41c7801227d20e0c009142d06fe0048a0c82e7002450f416d801227a20abc0091449054e00485f8826300245e9411d80122a2a08ac009177504060048b4281cb00245f940df80122b2206ac009173902f60048b8481770024531409f8012280a04ec009163d02560a691c900121a3c021833b012a12cc00486c529d6027204ac009013e10d4021833b086e093c32d869b0d1e1b14135814d056602540c3827903b208bc5ee40958012027c02182b3086a0cec21b824f0cb604d404a409f8012010c19d86c509e2136c25b83ed0e2502761f6812a812b4a6497f81d88103020412b81e7064e0f6c1ee8089858e00d2021d40700121a6c34786c504d6010c0958713029a06f40c4407980f238ec08a8e0880f3046c6c1405383360a42022c4fd0236113c72d8dc71ae9010e8cc814d0c260f5c36282f5239210dc21a825103c9009604a81a68043037c290905d233604342dc823109890076004801d13a6276c01089dd008627642fe80450832104c01284ad13ae19e443689c9206a25147d19584804b009401089dd0086276400e89d3139e512c9c089d0804b21bc3908024808b00844ee801d13a6014c4e7804509ba275c043802510ba3eb482f833d28860fe40e081bf294a5614a7640258012276c021802513b1014e00489db00862764029886f0e420096012945680a700844ee804313b2512c03c4043801200844ee801d13a6276c02980430bfe275c20b8045139e3efc03cd19913a101160fa905d073a13740e940439396010c4e78021008a2772029c009004a276a022d0d713a20074a7189d280870074a5589d2804300741a989d2803b52cc00e89cf0042513c4e840258cc22732010c00913ba13444ed801d139e273489e8679095a275a00ec00913ba276c33d8021003a2772010c9d1295e273200ec00913b6134c33d814d09de27344e58661226a055c2f381b10fe645f4834833d29e1004e08e8b0c802302ec004c6f7003a004c0088009139d007600e801300223f7c4e8401d8026007406a801113a50076010802500a62aac341866b0026004400e804500861c2c4c1815300161aac4ff89df136a160c19f8796803b004c00893831402004c008801d067e277a029c021004a1a0c00980110ade2aac45689df14020cfc00e40258042004c0088053067e0092029c0132706)) (q (ReplayFast.packedGroup 6 0x940de83ff0232127c94684e301ce06b201ac4df010d00961038065068e0cf43378341004a0ab401a803f0122198454c40918002360411580ac807f27ac59080010cc209b440d403586820d1c012820700ca0cf455485fd006a18ac3308ac113be2c542698960804b0d041038065068e0cf404d80fb001208cc012814d0256349c01ac5fd0bb6433c33d8a9a804b0d1c032820701f6002404d81bd0cde138c01284130832149c2af8035034e04a40c3818925d61ad404883fd041e1a0460583190d620c341474035868208cc2ed833d027a051c0a480351b664bf41fe83d502a20da41ad869705bd00d601f820f07360c6401a403f87fe08cc2ed833d0b0e2a8c2fd9307152e0cf433786b10bae4fa433b80ef007e12c47ed82411a4e08fc9398ae4807f054c49c803f06320c5c0b040ef85163ffc258939702a50096271866f0a62173c1fd83f90d461a3424e83d907aa0e7c07782650b12084401240fb840e06f49c081c507fe138c07d41c580ca0d1c103809b068206f4271859f152e120c06885db038a17f454e90d703c22c520e2cb2103c22cda04dc341067a082c0e284ad0826106454b8aa30bf6176c337855f0136160c3038841107e1c847d6905b20be2c82119c2d51641082e1ff81c589be0712103c065038f0d04152417384ba27f454b407389aa0972032c34700e6082c15682bd062601941198405040d01961ff81732332078c6ed83df00c905ce0b98405038d0c4e118801d0bfa177c30586eb107d0af61a3820b00e60cf415e814d062500d61c38034862713bc94f94b507ae10c48248331039210dc44c42bd853e090e0ff8173013e07048d081c68417007414f8073068e08c400e84fb067a17f4121820a851306fc4fe81c680e701cc14f801c80e700741a38073067a253c12187b7069a011c0008289106a145c42e862f057a3fc42f4831303b60d541a883451d46060477192c71bb50d3616a8aca80e717f419e807300390d2633094d5226246e2022c3d300890d16434872510ba3fc41878351056a4e8a0d2d0cf0cf62b32066c0cd0349045e08b81a48197032c0d2417582ea0692049c0930349010602081a481d7180407541218242069208dc11b034902fe05f81a4850f180414343438c4a0692004c6010011046630081188217042c0d241098212069207ec0fd034904b6300812c8137180404d40c38c02030a02ac05503490b5630082d486774b140d24005800a069219cd4ab03490cde2ad81a4866b358c0d243318c0235b2197cd5303490cb65cf81a48653143c0d2420d841a0692193c60122310c963009566863b13640d243198c0210e218bc6012aa90c5662781a4862322fc0d2430d8c0215d2181d54903490c0630092aa85ff0e5c0d242fd883a069217dd53303490bb6300953085d71fec0d242e9a8d20692171c59503490b761f681a485070a0c0d242db871e069216cd08d03490b5e84281a48227044c0d242cd904a0692164c92303490b164aa81a4815302a40d242bba1320692158c5a103490ab630082ba855716640d242a98e0a069214ac71103490a1630e81a4850318640d242738c26069212cc5f10349095e2f681a4845b16a40d242278b4e0692110c6010841087e3008fa284370aa40d242198c3e0692100c41b034907b620a81a483bf105c0d241538c02054a0eec6290349058e268816281130b1404440f98bb203e20e9c4ef04310746383844481a752ac06941afa95606ba048c5d10121073e9268740839b09cc2a441c5837a021a0d2c1a5158d070e0a681dc834b069411081c30cc207140ef81cd17b60cfc367885d1f5a3fc482f94f315f212b437941cd8386077c0d2822108162c020e2d407034a2c0411081c30cc21b3c42e8ff11f5a53cc269944f15a906960ef81c5027a08840e184fb0cc20aec367800110ba07340e781c3034a2c042688ae0834b3eb45809067058a05541a086c721062be481a8945095a01ac116851f1f465304088c1110349073e0e182210cc22ccc5a3927b040202020e2c1c5039b05e455241c595c20884a6981c30cc20714367885d20da462426684d104362df20e2c22103861984367885d20da4aa48c48b2909a248145a341c395d60d4c9c08ae1272a08845528b01067e50748ca8ad510ba12b47d6905f15f106be24a81ae817707b405d81e72a0a074a00bcb87175a005c5de40d3892a034a0d8c2bf05e506762c282b883234f1c0c3411786464ec40a590670682095c327825302aa1b1ca019395070a40d430886d9055640a2049c0930296419c32784cd068a0d0412b81550322045c56c4191899a111c9d0411784a605543638385206a13d430b9354812705e419193b10296419c1a082570126193c1a08117157e209407b41178f122b948ad811682f3052c833865b2391024e2f68092826f0c3455f40cd882a0c940174007837a001c0668f190d4e001c1e280cd026e404400c8625051d001e35381790016001a0bcc1790d4e001c0bb817b059105e635391db0782001c0bb817b2ad5032e06680cb1b3905d63888f2f008e0d3c74e81c3038a10747b7412382ba048a01cc25104aa00e2040c4d10102102c437953c82c702042744159a3c6099c0f1412b89b6073c9df412583c60c82090c4152949046e15890a4821f0ab4a6a403d83c600f2082c1cd0b7103ae26284950509) (q (ReplayFast.packedGroup 6 0x4ca4f832b0007000c00e40138142004c0228081237612b454d4045a9660ab4022806d0006176c05086d110ba3eb483688650fb2004c059805f050e0bb4a8c8b2d1862015c27a8dd501d6377c27f8daa808b176c05086d110ce1c8c42e906d002652cc03680b305960ccc0568b210186353c59691891f6a01440228348818752cc15689eb053e011c036805709ea03ac061802e815b176c3688865104602048dd94a30b06457400e40a1802652cc03682ad01424ec43378333167e2b044f285fd0182198493b8b250b06015c8cb40a1a9660ab400180a1293e0072050d4b3002602cc59f805f015a03fa009d4b300da0ab405980a1000603bc062818302d605dc0be8ddb1cda3a740098e20818b03140f18dda81df03bca59805f0816496c56c40efa9660ab403680b300ae13d407581e30c4503ae0bd80e2814352cc0368333003a52cc036833301d6102c07784ad15fa17ec9ef80a081df2b6492d805e81d72bbc4d2801c8167501c0a6942f270201b40bd80b3066600940a6943a81671a449c0940700da0ab4075825b029a128c07782a128a205ec0c18181016639948f78d8681674e04156814d07ae0724a9581d309de52d40ad824b02b2191432d864d01ea03ec35586af016620c400740fb9ec63d6c1388e1308762b0207ac14d067a50ea077c04704d209dc1f840eba70205e40089407055903a6012918481cf07a403281ca809b01340c540e380be101427d803b1f1e041c9ae84f50662188a06dd4b3046102de0ae88d880bf52cc02f8aba80df0ccc073405f80be045c02f939500de0cf402f9097016e017c03786e7055a052c19e909720ce07648c28aab0cc2515c43288230bb60a5c10f9109121e160c05a406f80de2aaa05bc6e7055a03d2037c06f099a017c05b80db155d02de26681d90cc2134426a8aad183e2ac40718ab480df043c0ec405f816e017c54b8a2d03b2198c755833f155a4da433c806e816f2a5c0ec86e701d203ac558840b00da000455786c5001a430c05b801d05f20b72075c0e9152e0764373833f000203bc2ed89a500122aac00e866124e6360436586770cf6133455a8aad1a5a083c24a83651c16040c07540ef81d20a5400040e98666007405bca97016e076454b89a513362ad407484d309aa2ac49c08aae816f076419f894f016d039e1248259043609fc0f9912f023615b4ace866f05fe0b14155855f01cd03a616c8aac80bb081402e401f803e078a038c2ab0d0201c2073c6b1024e24c2069c66f0d8a033e2a381a68193085c35982f70562053c19b40c38602122435940b3846e553204dc187031209e49a7409184e64d52047c37707c9022659c890b165e073c560405580aa089c1944083833a08ea02fca97056e28b202ec21b2025016e0fa90da80a719bc1714023900a218c8ca8136801f008c0298025001e0ccc000405380a604d4007910925fe0d04809801080a7003c011805b018614cc00c84130832157c299813925fe1a8434a80d300a6404c01f405b834e003c02e805f0c462b040118fc100b6032406780830166508c07090530049020e560832102ce508c98386e480b70884192805b0246508a035d4b503c5017e02581a680bb0f1409c800f034e013602e8f53009705340f140498096012471740238682003c01182850afa069c026901301520c541e182dc809b003c011857d034e08040f68481050a077c047804103ea02a4349869f028e063c0eb811f05cd008e00781ed05d6008c020804d010604d41a192ff051d013646894b5275207d4a5d81df0249008e10081ed027200648088303051d003e19e86a700461744361800f1b660134156852d034e051c0a4805f047208bc147405f80ca0ee4347869b001a1a941ff805f05a203bc035939f051e0a5c074406b8136403a026c3b904320104147822f201e10345ee839b04220132011c08900461b6c156814b01f5008e044809100460224347869b0d4a1c1c209806501f613040a4806b0516039c9a940fb8a5a069a02fd397260e345a011c0890d4e1a6c352847900464e5c11a809100ca4c1c262872f043e16ca011c0890d4a466c02f83ff0045017e04486a52336111c006833d020a13ec03280ef0a1601fc07d905f158a2b7c471805f039e515a07dc0fb10dd0416048808881df1c1c03280ee81f71c8407d402380fe0a9c0ec802301bd03ee285945681df04b4156406b855a0194209868f0d361a9403583fd06ce15ec04dc39b033d01ae15680650d1e1a6c00686a507fe0cf41f7806b0af2026c14782970b3607bc168812d01d317f4569950e813703a404d40898d1e1a9c34d800d0d4a0864139804103da080404482f528c20fbc808822f0af211e409a8bdd2a42130404dc36905cd022604481ed008209cc34786a70d361a942e9809b05160ff48fa80e7a73e0d9a04dc09b03590226129869b0d4e1a3c13980e7040207b410c82a9052a0bd41ec83d501120b9c0778135034e07dc08f832081df404414740e7a38a11e40d984b0813708040f68135202208641494091a9660ab2032c4130832157a01bc4f909c60c82001c25b053e011c10f910900220d040aa83230296419c323821f000600dc088403f802200941a981bd00ca0a9401f80b11ebe004401282a50162030c7b34065802200940688f671d3a54e41a58f2f0602138c082403f8022) (ReplayFast.packedGroup 6 0x1ca00918f067a00b41bb80b8805b0ae415991a1026100ae01a801903c600849138003004a00ac016811306764c5c9839305031a00c401982fb09ce061c0d09104805b010c0f1805f280200b401f404382da090c19f81fe807f00dc1bb8d7f1dfe097c761402d83fa4064128828e805700d400c81e300be00847fa92270006009400380a7005a00ac12a9317051e0a440899019067a090c10982ab072a476c01b83771212341a01bc2b9056604040148130806b000c0128019006a017c0108245053a08c41528029003900d6001821a8033000c07e8295037a0ba2003c6a7006e00fc0038139000600d4354801903ba00dc07e869503c6010c11c80a9061206e425780d28087000c05486a10d2a001c354818509da12bc067403f8306000201bc0030d5200640ee8239065a00dc09c805f2ad6031c1514019806e000c05486a10d2a04e400386a9078a056c00c84a1008e13ec1418305045e08d47cf8f791d3a151c261803e806b000c09c80070d5200dc01a83c502b60064250804709f60a0c182822f046a3e7c7bc8e9d1dce038401fc0491bf20ebc6f488f4806b00dc001803501fa012a01bc695000604e41e084a1017e500201ac05f2ad605ac0004025868e0b32010c003022d005624e810a80133f4c02f400380ae000ca4f8037009a52cc0048015004208f413581eb27020cfc01f81e68043005401a8003009a00940048021067e010c1128069009a0024112867b207e21cc41180350bfa0a3402f85dd0d22182a021d381053a06f49c0805f13fa02642ee833310e621c443787d910461fac401890f274e160c09e887b01e20452010c22904de4e040b94015806e000c0268009002a09ac11484df008900560048037006a000c19f84f5008601940de802100be07942ee867901f2410c08e85830bea0de43418495002a021a032c04309ea000c022c0a3066606f4341849501ce021a021c04d001200dc00194b3047a0ccc0364037800601340128009293e09149c0829d084e06f433482cb05860a941638d4d053616ec26f867900420a9a01ac0570006527c00482a5001200d401b81f0807f135405d4037804a35343348009006a0b1c001949f058600dc9c0829d0536109c2dd8679095a0a9a01bc04d0012091201ac009008a036c01a8871009a0b0c122905f27020a9c2568098806b1f1c01b800306660a5c0268009289a00fc15c8115037a00d424a8683035e01940ea81cb03d100fe004800306660a5c02f944d0cde0134a5980251fa646bc2c181db04fa487c052803f037a40041568083008602d201fc5830012000c199944d0cde0134a59803f055a020c86f804381b2157a01fc4e307f2104c337829b0abe1254a614037852e002406d804500120b0c33d903f10de200c35d8025084a111c3f587c700060ccc026944d00be54b401f853b0cca0ddc8d7884d03b60ad413e90032002010c0b280f3025211042418037034d00fe15c93810261000ea5980250012000c16a82ad270206f403c8035007e52cc00182ad09c6002400194b3004a0b541569381037a01e401a809910ee1c944378fc710e6208c3c885b90d321a34039829903f6028413786c704c901ce001807929660ab40de85b90d1a1a642418009004a0b549c08035013221dc392886f1f8e21c43f9887310461e44212867b08b607ec050810704ca116436380728143002400194b3004a0b541569381037a01e401a8099009a21dc392887310461e444378fc703f60abc152814b03520cf410a40998bfa026203cd4b300060ab401282d50012146403c801c81330a744a5829a80f30ffc2fe941f107e1bac0e381bd054a052c0d5403f85120702001c04d0012000c1858245049a00fa001c00900060a92034c9fd00bd015e00480da809b002406d806900f20cfca5984fb055a0094004805f03c610148d08a511f1e093c0e480e3078a015c1778327009901a603c94b309f60ab40128009029a13bca1794b51f9e099c322864d00be0f7c52881bf01460dec8cc805f14a213ec0e491e302b6159408a83771ef63dd4034817e80f3002415294b309f60ab403c4051884e12a201dc5b50b7e0adc19f831b061d009600480de8027041c01d40098166002401280b32966002457280132966014415680b300122b941708079a93e000e9d880028027515c42e8fad207e19ec00984ad1599014600480b329662b942fe85db272a014455f866104060692028d395016652cc57284ad0406004c012c661157d004e2ed86cb15bd00260098051001207441264009a966017c2719395037a2b6403c813d251a069c19e81290012009404c80a0804b0ccc0124009800200240c440a1a96628ea04cc079027a10a42ed86d110ba3fc443287d910c61ae416586631a424ee45548afd24aa0074068820f030e0264052951902be0ffc0db4051814201442fe80130bb6017c86b86d110ba3eb406180c5027a02b2062c1bd251a0cf482f86351579030e2ed86d110ba3eb443187eb10ca1f642fe81bd00be534c09e928d067a109c33083cd09c6092406886750666064404c827504f254641f5828f07fe0ddc01a94e707f201fc104901b0ac1028602880a1027a017ca6980ad90ae2a62050c013037a0284012928c8143014400981bd296600440fa80090312138c9e34051a72a004a022d37901d1004ea59806d055a)))) (q (q (ReplayFast.packedGroup 6 0x14a00fc05f002600b406d801f0b8a005c0f3802104ba353455f401f802e000c19e81170089005e011802d002e13d400f800b0001007e00180cd05ca080401740178006008c9d8801301b600b404a8017004a00a40209545003e00ba014c0030d660154081813b005209ec0d18f328053000c35980a9005a032458282d32a89009606d802d00322afc04e809f0052017a00bc00301520ccc0158017060e430c0e690de8047004c03480db005a008c0128f670326066c0cb8e6d1f3a393c6ed84d328fe01644c8402581b60cf419f918504b9008e2688f9d032a06640cd8ddb1cda393c7b3808b067e200493e80ae8027000c002c0050042004400194b5086a193432d84ef029a50bc1eb952b000a1b1494f80392a6a0b6c0188387051e0dec80c8013012d006e08b809c8027060c07640098006002406d8583052a00b400986a3137621748368227045a0a04206805f03c653dc03684f50e65004e00182b100fd00260018013052a00b435282ab045a0ac435182810036002401281c10046097415f836f065600da011c0030556091c2ff82b10262160c375881f00450096024832b004901268f38025057e00de0d8937702d202da012c07915be46f403f40098006006c15582b10b06009455f919510ca2214004807e804b527c098824704ba17fc33c833f207a21cc442802380122afa00dc00300260a5401682ab004e006c0118003052a00b402f800300a6509403780888047000c158801b05560a5401680270b0600b4268805f008600a401b8c950139006e0018013052a00b434586a5045a0ac4a4f82bf06560ef417984232a164ddc027831e8027000c14a802d05560ac42c180130046009c01281f1004213448418873105615c444288710cf217fc00d810103f2275200dc66710aa05b419f82b727222d948f58141027e10ac00d8552804b009c01281e4804f000c08b8080804b000c08b80811546055c47980e48047000c2c182b10556004c14a802d09a2527c040802303ca2a8c01d833f00a20352011c0030556160c15880130006160c14a802d09a2420c439882b00ba15c2009c023004a004a011d49f05c2527c0118131048e079c12e85ff0cf220a482f91c70cce0adc9c885bb0c6221bc8f5835d01ba1f1c7e38553061e023400d402395be008c82f91bd0b6221bc53a8d5b1661009626b8025004629dc5e78c3914250096001811705c1008e33c85ff219e46f48df40138006079c09881c111e6003e08b825c801b000c006944f0d06078c0078013004611ec23c91c508660e4c0dd82fd00ce492c11a822f09ee02448fa40238006003c090800d032e0ca404c4013805a021c0098988801f00b4a2781e30c46000c0068683005a3f44399808303da0804140926900ce044c6b5802700fd0036006944f00be000c0068683005a078c0308023099a188c3998281021a0dfc358800f0359008e001800d0d06018406d8049157e008c012879b0c5a18ec0258073043a0c4433682b103b621ac358404b860e040c92740498106456c06d4047800600b402580db26920db4089805b008e0124267908880b70f342f3915b011e0192025c0db0fa61f64836886520b601b200bc30702060ccc178400d800601f406d805f0bce0034089836d27324c1c00b808307ee0f341ff85ab07c9005e001807d0226451ca5a400d809600b402d805f01b60034183808324b6005a02dc0db00be179c025802d00b6492c03186d510ba41b4a5a808321de1c24026406380be00b406d804724b652d4041405b8006160c14080db0bce1b4442e906d00b64664036405b81b653dc026925b2332020a025c02d00b6012c030806b2a8a3a740318f2e80d7012c9a0806a80c301ec03e840c8097016c03d806100fa0c1c00180db00961a4c34f82ab015200b402f85e7022e0d9c366843110ba020ca18801680b7234435990bb060e000c175813500ea036c035809300b5018600180a90622044c158832f05d61acc588804100c1012e32f86630095026632081708113128c1678427017901a60de81e280a70b0c0348052810f000c0658622808752cc0214037a96600da00bd4b3002d020ea598ae480f352cc1014073a96603da013d4b3004d01b6a5982c080d352cc0584065a9662e9a02bd4b315b1014ea598222809b52cc5de404ba9662a32024d4b31731011ea598b86808b0aec008403f810a035c85c874f0eca4b7c610814304b60b2c1858010806b045c008403383c63e72018c6c504ae0fd417a402d848a000c08b8a9f006a00b4001806f006600c400e4035959e000c08b8a9f15820914330802d000600cc19f941d0cf62b6c02f85e720b621b4365917d10ca16d457484cd0fb24a7c340805307fe023c03f402d8006045c54f8ac1005a00cc5678d4d146100b6122805f006a111c00181171582416c016944f011100b6019833f005a28c201ac033158219843418003022e19b401a82e3153e20ec57440358bce017a019d4b315dd00b600185e70cc63aac365802d159d00c6001899b005b0b645744005829a13bc002402b84b20b5c16482fd021100968d1902b20f1006600c802507ae13bca9b84a123b604bca3d40258032000c00381e3006a00ac12c80a3041a12848ed8133004a044c188833b1e064c1c04d84bb03420ff2012c019006a000c0158259041a476c0f1805f004a) (ReplayFast.packedGroup 4 0x6a007c005001600b404a81e300be121400980191f2a003c8aa8f61036a06840d18e671c9626446e9400f80060cfc0074013800a00b401185c4801b0084000800b001200140168011157e465442e8fad002600345664013801601e2008c0c10816528c013400b829a52d421a864d0c8a13bc00583d72a69002e362800b072a489c132840d034d0036aac802c8017000c03840058006001406d802d028a19848ca88630fd6015ca72836d022601fc87d805e800b513c04184f5001a120c0a2800301b619848ca842710c61fac21e836d022601fc06d802d0e12017a000c003000a000c0008021005a004c00580c108164cbc013400b8006004c000802105c22afc8ca885d1f5a417c56f82fb0d024c1c18e805f03c63de41bb807e80030044001802d00260004005808300be496c00b8047009a0ffc1974017937621748368016802300b400080111f2e05ec0b7818103063a5c7348e1f1b1206d401f80850e8602ac6ea401180020084008807f005a004c04189bb10ba41b402f801f002f1c2403640118006095c158832f066a0b2435982010abe0042009c0170026036c0168025003e0254019401f890600f40164017803e009400b8013005a036c01484d1053900a60018f99093600ac01a401f803e0a6a012c01f09ea0a6a011c003022e)) (q (ReplayFast.packedGroup 3 0x352008c003001e01bc005400f800a004c19f8013001e0044002802d053a13440f8803b00a2037a009c003005a0044007825d000a004c008802280271344135826304c2002c378905505b22a8c04e867900a219a48c494b700ed0046005944f0022004c0018005005a102c00582d914ee19e42ff9365157d004e0018005005a0044205833f00163ab4437905f05b22b7a008c003001e00b4002800100120034521800b05b22a8c02f8005005a0004004800d00f2418a007d44f0015003600181170021002e006800300be002c002802d001e093c05e91a1067e045c137400f8006017c0058005005a003c55f85c5067e) (q (ReplayFast.packedGroup 2 0xc0048015000a001c07e832902e90026000849f000b0004001810a8003000c08b800b001e00040e1802d0026001400881630006002c00982d9000a2a7456f899b00390006000800b001e070c0048013000a00b400680788027000c005800f0386017c029801105b200140168043053a46841e6809d1f6e) (ReplayFast.packedGroup 0 0xc00083390002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31514 : (runProg 6 (evenMask 217) (s31514,get4 s31514 0) p31514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h46 h64 h78 h79 h87 h91 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u71 := (R u103 (R u87 (R u79 Z327 79) 87) 103)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u117 (R u103 (R u87 Z2848 87) 103) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31514 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z915,(R Z5153 u106 106),Z915,Z915⟩,⟨Z2041,Z5970,Z2041,Z2041⟩,⟨Z2859,Z7122,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4132 u27 27) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,Z5398,Z1125,Z1125⟩,⟨Z2241,Z6306,Z2241,Z2241⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7447 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4382 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1406 32),(R (R Z5505 u27 27) u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2463,Z6602,Z2463,Z2463⟩,⟨Z3292,(R Z7666 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z697 78),Z4636,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5755 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2665 u119 119),Z6861,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3495,(R Z7822 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z5177,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2082 u102 102),(R Z6054 u71 71),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z2906 u119 119),(R (R Z7169 u46 46) u64 64),(R Z2906 u119 119),(R Z2906 u119 119)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4276 u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1202 32),(R (R Z5425 u27 27) u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2290 u106 106),Z6370,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3094 124),(R Z7488 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4420,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1496,(R Z5550 u106 106),Z1496,Z1496⟩,⟨Z2494,Z6662,Z2494,Z2494⟩,⟨Z3331,(R Z7704 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z747 79),Z4678,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,(R Z5785 u106 106),Z1818,Z1818⟩,⟨(R u124 Z2703 124),(R (R Z6928 u46 46) u71 71),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3581,(R Z7852 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3827,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1023,Z5331,Z1023,Z1023⟩,⟨Z2160,(R Z6130 u30 30),Z2160,Z2160⟩,⟨(R u121 Z2931 121),(R (R Z7256 u30 30) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4309,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2346,Z6442,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7538 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z619,(R Z4506 u102 102),Z619,Z619⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5573,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6716 u71 71),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,(R Z7754 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z793 79),(R Z5076 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u68 Z1859 68),Z5813,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),(R (R Z6998 u30 30) u71 71),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3629⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1098 u30 30),(R Z5378 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2219,Z6222,Z2219,Z2219⟩,⟨(R u57 Z2952 57),(R Z7376 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4350 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1320,(R (R Z5484 u27 27) u91 91),Z1320,Z1320⟩,⟨(R u103 Z2435 103),Z6510,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3207,(R Z7627 u46 46),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z681 78),(R Z4582 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1689 65),(R Z5682 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z6787,Z2609,Z2609⟩,⟨Z3430,(R Z7787 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z879,Z5106,Z879,Z879⟩,⟨Z1936,Z5839,Z1936,Z1936⟩,⟨(R u53 Z2758 53),(R (R Z7036 u64 64) u71 71),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z941 u27 27),Z5158,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2046,(R Z5990 u30 30),Z2046,Z2046⟩,⟨(R Z2881 u64 64),(R Z7132 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z182 1),Z4160,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1160 87),Z5404,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2249,Z6326,Z2249,Z2249⟩,⟨(R u121 Z3039 121),(R Z7460 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4393,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5524 u102 102),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6618,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3298,(R Z7677 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u78 Z701 78),Z4650,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5764 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2670,(R Z6877 u64 64),Z2670,Z2670⟩,⟨Z3505,(R Z7833 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z5189,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2095 57),(R Z6078 u71 71),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2910 u119 119),Z7191,(R Z2910 u119 119),(R Z2910 u119 119)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4287,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1212 87),(R (R Z5430 u27 27) u91 91),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2319 u46 46),(R Z6386 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u124 Z3098 124),Z7504,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4480 u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1531,Z5555,Z1531,Z1531⟩,⟨Z2498,(R Z6674 u46 46),Z2498,Z2498⟩,⟨Z3351,Z7720,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),Z4690,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1828 4),Z5792,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2710 124),(R Z6944 u71 71),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5338,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2190,(R Z6154 u46 46),Z2190,Z2190⟩,⟨(R u121 Z2935 121),(R Z7282 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4315 u27 27) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1282 u91 91),(R (R (R Z5471 u27 27) u91 91) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u78 Z2390 78),(R Z6454 u30 30),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3158,(R Z7556 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4556 u106 106),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1611 32),Z5586,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6733,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3388,(R (R Z7759 u30 30) u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5088 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1864 68),Z5819,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R (R Z7012 u46 46) u71 71),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1104,Z5383,Z1104,Z1104⟩,⟨Z2224,Z6246,Z2224,Z2224⟩,⟨(R u57 Z2956 57),(R Z7391 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4356 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R (R Z5489 u27 27) u91 91),Z1328,Z1328⟩,⟨Z2439,(R Z6530 u64 64),Z2439,Z2439⟩,⟨(R Z3232 u64 64),Z7641,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4592,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1703 65),(R Z5687 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2622,Z6821,Z2622,Z2622⟩,⟨Z3446,(R Z7795 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z888,Z5113,Z888,Z888⟩,⟨(R Z1948 u46 46),Z5845,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2762 53),(R Z7052 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z956 87),Z5165,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R Z2055 u39 39),(R Z6014 u46 46),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2898,(R Z7141 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z207 65),Z4184,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R u87 (R Z1179 u71 71) 87) u119 119),Z5411,(R (R u87 (R Z1179 u71 71) 87) u119 119),(R (R u87 (R Z1179 u71 71) 87) u119 119)⟩,⟨(R Z2267 u60 60),Z6342,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3086 124),(R Z7475 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z543 u91 91),Z4404,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1470 u30 30),(R Z5530 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2483,Z6634,Z2483,Z2483⟩,⟨(R u124 Z3307 124),(R (R Z7684 u46 46) u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u79 Z732 79),Z4657,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1790 u39 39),(R Z5770 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2691 u60 60),Z6881,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3531,(R Z7841 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R (R Z5320 u27 27) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2123 121),(R Z6094 u71 71),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),(R Z7228 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z334,Z4292,Z334,Z334⟩,⟨Z1224,(R (R (R Z5447 u27 27) u91 91) u102 102),Z1224,Z1224⟩,⟨Z2325,Z6402,Z2325,Z2325⟩,⟨(R u124 Z3102 124),(R Z7511 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4486 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1536 78),Z5560,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2502,(R Z6688 u64 64),Z2502,Z2502⟩,⟨Z3357,Z7730,Z3357,Z3357⟩⟩,⟨⟨Z758,Z4704,Z758,Z758⟩,⟨(R u4 Z1836 4),Z5798,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),(R Z6976 u71 71),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3840,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5357 u102 102),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2198,Z6174,Z2198,Z2198⟩,⟨(R u121 Z2939 121),(R Z7292 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z384 u71 71),(R (R (R Z4330 u27 27) u91 91) u106 106),(R Z384 u71 71),(R Z384 u71 71)⟩,⟨Z1302,(R (R Z5475 u27 27) u91 91),Z1302,Z1302⟩,⟨Z2404,Z6474,Z2404,Z2404⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7567,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4567 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5667 u102 102) u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2581,(R Z6744 u46 46),Z2581,Z2581⟩,⟨Z3415,(R (R Z7763 u30 30) u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5094 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1888 53),Z5824,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2750 117),(R (R Z7026 u64 64) u71 71),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1114,Z5389,Z1114,Z1114⟩,⟨Z2233,Z6270,Z2233,Z2233⟩,⟨(R u121 Z2977 121),(R Z7407 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z436,(R (R Z4365 u27 27) u91 91),Z436,Z436⟩,⟨Z1335,(R (R Z5494 u27 27) u91 91),Z1335,Z1335⟩,⟨(R u79 Z2443 79),(R Z6546 u30 30),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3237,(R Z7647 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z689 78),Z4608,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1720,(R Z5692 u102 102),Z1720,Z1720⟩,⟨Z2635,Z6836,Z2635,Z2635⟩,⟨Z3472,(R Z7802 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z899,(R Z5131 u102 102),Z899,Z899⟩,⟨(R u103 Z2005 103),Z5852,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2783 117),Z7076,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z5171,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2065 103),(R Z6030 u71 71),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2902,(R Z7157 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z228,(R (R Z4254 u27 27) u91 91),Z228,Z228⟩,⟨(R u32 Z1193 32),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u124 Z2276 124),Z6354,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3090 124),(R Z7483 u46 46),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4415,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,(R Z5544 u106 106),Z1476,Z1476⟩,⟨Z2488,(R Z6650 u64 64),Z2488,Z2488⟩,⟨Z3319,(R Z7691 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z738 79),Z4668,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u103 Z1802 103),(R Z5778 u106 106),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2697 124),(R (R Z6900 u64 64) u71 71),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3563,(R Z7847 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5325 u27 27) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2131 u106 106),Z6114,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2927 57),(R Z7251 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4298,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1244 57),(R (R (R Z5452 u27 27) u91 91) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2334,Z6422,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7523 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4494 u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1546 78),Z5566,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2506,(R (R Z6700 u46 46) u64 64),Z2506,Z2506⟩,⟨Z3375,(R (R Z7744 u30 30) u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4720,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u68 Z1851 68),Z5803,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2731 53),(R (R Z6991 u64 64) u71 71),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z5362 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2212,Z6202,Z2212,Z2212⟩,⟨(R u121 Z2943 121),(R Z7342 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4338 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1315,(R (R Z5480 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u103 Z2429 103),(R Z6492 u64 64),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3199,(R (R Z7593 u30 30) u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z640 79),(R Z4573 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1659,(R Z5673 u102 102),Z1659,Z1659⟩,⟨Z2602,(R Z6760 u46 46),Z2602,Z2602⟩,⟨Z3422,(R (R Z7768 u30 30) u64 64),Z3422,Z3422⟩⟩,⟨⟨Z859,(R (R Z5098 u27 27) u91 91),Z859,Z859⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5831,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2754 53),(R (R Z7032 u46 46) u71 71),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3914 u27 27) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1119,Z5393,Z1119,Z1119⟩,⟨Z2237,(R Z6290 u64 64),Z2237,Z2237⟩,⟨(R u57 Z3010 57),(R Z7433 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4373 u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1339,(R (R Z5499 u27 27) u91 91),Z1339,Z1339⟩,⟨(R u103 (R u79 Z2447 79) 103),(R (R Z6566 u30 30) u64 64),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨(R Z3259 u119 119),(R (R Z7651 u30 30) u64 64),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u78 Z693 78),Z4624,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1734,(R Z5698 u102 102),Z1734,Z1734⟩,⟨(R Z2660 u119 119),(R (R Z6847 u30 30) u64 64),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3488,(R (R Z7814 u46 46) u64 64),Z3488,Z3488⟩⟩,⟨⟨Z908,(R Z5148 u106 106),Z908,Z908⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u119 119),Z5859,(R (R u103 (R Z2027 u71 71) 103) u119 119),(R (R u103 (R Z2027 u71 71) 103) u119 119)⟩,⟨(R Z2805 u102 102),Z7087,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z916,(R Z5155 u106 106),Z916,Z916⟩,⟨Z2042,Z5974,Z2042,Z2042⟩,⟨Z2865,(R Z7124 u46 46),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z176 1),(R Z4142 u102 102),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1126,Z5399,Z1126,Z1126⟩,⟨Z2242,(R Z6310 u30 30),Z2242,Z2242⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7449 u30 30) u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4384 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R Z5508 u27 27) u91 91),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2472,Z6606,Z2472,Z2472⟩,⟨Z3293,Z7671,Z3293,Z3293⟩⟩,⟨⟨(R u78 Z698 78),Z4642,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1761 u102 102),(R Z5757 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2666,(R Z6868 u64 64),Z2666,Z2666⟩,⟨Z3498,(R Z7827 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z5182,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2083,(R (R Z6062 u30 30) u71 71),Z2083,Z2083⟩,⟨(R Z2907 u119 119),Z7170,(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨(R u78 Z262 78),Z4280,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1205 u23 23),(R (R Z5426 u27 27) u91 91),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2295,Z6374,Z2295,Z2295⟩,⟨(R u124 Z3095 124),(R Z7500 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4474 u102 102) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1497,Z5551,Z1497,Z1497⟩,⟨Z2495,Z6666,Z2495,Z2495⟩,⟨Z3337,(R Z7708 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z750 79),Z4680,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1822 4),(R Z5788 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2706 124),(R (R Z6931 u64 64) u71 71),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z5332,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2161 u46 46),Z6138,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2932 121),(R Z7261 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4311,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2347,(R Z6446 u64 64),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7542 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4508 u102 102),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u87 Z1594 87),Z5575,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6725 u71 71),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,(R (R Z7755 u30 30) u46 46),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z797 78),Z5080,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1860 68),Z5816,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R (R (R Z7000 u30 30) u64 64) u71 71),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1100 u30 30),(R Z5380 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2220,(R Z6230 u64 64),Z2220,Z2220⟩,⟨(R u57 Z2953 57),(R Z7384 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4351 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R (R Z5486 u27 27) u91 91),Z1322,Z1322⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6514,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3208,(R (R Z7629 u46 46) u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z682 78),(R Z4584 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1692 65),(R Z5683 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6791,Z2610,Z2610⟩,⟨Z3441,(R Z7790 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z882,Z5107,Z882,Z882⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨(R u53 Z2759 53),Z7038,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z942 u23 23) u27 27),Z5161,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z2050,Z5998,Z2050,Z2050⟩,⟨(R Z2883 u64 64),(R (R Z7133 u30 30) u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z4161,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1166 87),Z5406,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2253,Z6330,Z2253,Z2253⟩,⟨(R u124 Z3083 124),(R Z7464 u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z515 u15 15),Z4395,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1447,(R Z5525 u102 102),Z1447,Z1447⟩,⟨(R (R Z2480 u46 46) u64 64),Z6622,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R u124 Z3301 124),(R Z7681 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z702 78),Z4651,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1765,(R Z5766 u106 106),Z1765,Z1765⟩,⟨Z2673,(R Z6878 u46 46),Z2673,Z2673⟩,⟨Z3506,(R Z7836 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z5192,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2100 57),(R Z6082 u71 71),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2914 57),(R Z7198 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4288,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u87 Z1215 87),(R (R (R (R Z5444 u27 27) u91 91) u102 102) u106 106),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2320 u46 46),Z6394,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3099 124),Z7507,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4482 u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1532 78),Z5557,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2499,Z6678,Z2499,Z2499⟩,⟨Z3352,(R Z7727 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u79 (R Z755 u71 71) 79),Z4692,(R u79 (R Z755 u71 71) 79),(R u79 (R Z755 u71 71) 79)⟩,⟨(R u4 Z1831 4),Z5794,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2715,(R (R Z6945 u64 64) u71 71),Z2715,Z2715⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3835,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5353 u102 102) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2194,Z6162,Z2194,Z2194⟩,⟨(R u121 Z2936 121),(R Z7283 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4316 u27 27) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1288,(R (R (R Z5472 u27 27) u91 91) u106 106),Z1288,Z1288⟩,⟨(R (R Z2395 u102 102) u106 106),Z6462,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7561 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4558 u106 106),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1612 32),(R (R Z5664 u102 102) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2560,Z6737,Z2560,Z2560⟩,⟨Z3390,(R Z7760 u30 30),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5090 u27 27) u91 91) u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R u117 Z2747 117),(R (R Z7015 u64 64) u71 71),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,Z5384,Z1108,Z1108⟩,⟨Z2225,Z6250,Z2225,Z2225⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7393 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4361 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1329,(R (R Z5490 u27 27) u91 91),Z1329,Z1329⟩,⟨(R u79 Z2440 79),(R Z6532 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R Z3233 u64 64),(R Z7642 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4596,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1706,(R Z5688 u102 102),Z1706,Z1706⟩,⟨Z2623,Z6823,Z2623,Z2623⟩,⟨Z3469,(R Z7796 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z894,Z5114,Z894,Z894⟩,⟨(R Z1949 u46 46),Z5846,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2763 53),(R Z7058 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u91 91),Z5167,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2061 103),Z6022,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2899,(R Z7144 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z208 65),Z4185,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R u87 (R Z1180 u71 71) 87) u119 119),Z5414,(R (R u87 (R Z1180 u71 71) 87) u119 119),(R (R u87 (R Z1180 u71 71) 87) u119 119)⟩,⟨(R Z2268 u60 60),(R Z6346 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3087 124),(R Z7478 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z546,Z4408,Z546,Z546⟩,⟨(R Z1471 u30 30),(R Z5531 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2484,(R Z6638 u46 46),Z2484,Z2484⟩,⟨(R Z3314 u96 96),(R Z7686 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u79 Z734 79),Z4659,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u103 Z1796 103),(R Z5773 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2692 u60 60),(R Z6882 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3534,(R Z7842 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R Z5321 u27 27) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2125 121),(R (R Z6098 u64 64) u71 71),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),(R Z7234 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4295,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1234 u96 96),(R (R (R Z5448 u27 27) u91 91) u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2326,Z6406,Z2326,Z2326⟩,⟨(R u124 Z3103 124),(R Z7518 u46 46),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4487 u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1543 78),Z5562,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2503,(R Z6690 u46 46),Z2503,Z2503⟩,⟨Z3359,(R Z7731 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u32 Z777 32),Z4708,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1837 4),Z5800,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),(R (R Z6978 u46 46) u71 71),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3841,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5358 u102 102),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2206,Z6178,Z2206,Z2206⟩,⟨(R u121 Z2940 121),Z7295,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z387,(R (R (R Z4332 u27 27) u91 91) u106 106),Z387,Z387⟩,⟨(R Z1310 u30 30),(R (R Z5476 u27 27) u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2407,(R Z6478 u46 46),Z2407,Z2407⟩,⟨(R (R Z3183 u30 30) u46 46),Z7576,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4568 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5668 u102 102) u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2582,Z6745,Z2582,Z2582⟩,⟨Z3417,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5095 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1891 53),Z5826,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),(R (R Z7027 u46 46) u71 71),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1115,Z5390,Z1115,Z1115⟩,⟨Z2234,Z6274,Z2234,Z2234⟩,⟨(R u121 Z2979 121),(R Z7410 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z440,(R (R Z4366 u27 27) u91 91),Z440,Z440⟩,⟨Z1336,(R (R Z5495 u27 27) u91 91),Z1336,Z1336⟩,⟨(R u103 Z2444 103),(R Z6550 u30 30),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3244,(R (R Z7648 u30 30) u46 46),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z690 78),Z4615,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1723,(R Z5693 u102 102),Z1723,Z1723⟩,⟨Z2639,(R Z6840 u30 30),Z2639,Z2639⟩,⟨Z3475,Z7806,Z3475,Z3475⟩⟩,⟨⟨Z901,(R Z5133 u102 102),Z901,Z901⟩,⟨(R u103 Z2008 103),Z5855,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2784 117),(R Z7078 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z5173,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2066 103),(R Z6042 u71 71),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2903,(R Z7159 u46 46),Z2903,Z2903⟩⟩,⟨⟨Z244,(R Z4267 u102 102),Z244,Z244⟩,⟨Z1195,(R (R Z5422 u27 27) u91 91),Z1195,Z1195⟩,⟨(R u124 Z2278 124),Z6358,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3091 124),(R Z7484 u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4416,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1478,(R Z5545 u106 106),Z1478,Z1478⟩,⟨Z2491,(R Z6652 u64 64),Z2491,Z2491⟩,⟨Z3321,(R (R Z7696 u30 30) u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z741 79),Z4669,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u103 Z1803 103),(R Z5779 u106 106),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2698,(R Z6904 u71 71),Z2698,Z2698⟩,⟨Z3566,(R Z7849 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5326 u27 27) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2151,Z6118,Z2151,Z2151⟩,⟨(R u57 Z2928 57),(R Z7252 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4299,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1245 57),(R (R (R Z5453 u27 27) u91 91) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2342,Z6426,Z2342,Z2342⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7525 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z595,(R Z4496 u102 102),Z595,Z595⟩,⟨(R Z1548 u96 96),Z5568,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6706 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,(R (R Z7747 u30 30) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4730,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u68 Z1853 68),Z5805,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2732 53),(R (R Z6993 u30 30) u71 71),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,(R Z5373 u106 106),Z1076,Z1076⟩,⟨Z2213,Z6206,Z2213,Z2213⟩,⟨(R u121 Z2944 121),(R Z7356 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4340 u27 27) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1316,(R (R Z5481 u27 27) u91 91),Z1316,Z1316⟩,⟨(R u79 Z2431 79),(R Z6494 u30 30),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3200,(R (R Z7596 u30 30) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z641 79),(R Z4574 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u1 Z1663 1),(R Z5679 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,(R Z6763 u64 64),Z2605,Z2605⟩,⟨Z3424,(R Z7775 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z864,(R (R Z5100 u27 27) u91 91),Z864,Z864⟩,⟨(R u117 Z1914 117),Z5834,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),(R (R (R Z7033 u46 46) u64 64) u71 71),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3935 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1121,Z5395,Z1121,Z1121⟩,⟨Z2238,Z6294,Z2238,Z2238⟩,⟨(R u57 Z3011 57),(R Z7440 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4374 u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1340,(R (R Z5501 u27 27) u91 91),Z1340,Z1340⟩,⟨Z2454,(R (R Z6568 u30 30) u64 64),Z2454,Z2454⟩,⟨(R Z3261 u119 119),(R Z7656 u46 46),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u78 Z694 78),Z4626,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1735,(R Z5701 u102 102),Z1735,Z1735⟩,⟨(R Z2661 u119 119),(R Z6852 u46 46),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3489,(R Z7816 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z911,(R Z5149 u106 106),Z911,Z911⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u119 119),Z5862,(R (R u103 (R Z2028 u71 71) 103) u119 119),(R (R u103 (R Z2028 u71 71) 103) u119 119)⟩,⟨(R u53 Z2807 53),Z7107,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R Z5156 u106 106),Z917,Z917⟩,⟨Z2044,Z5978,Z2044,Z2044⟩,⟨Z2878,Z7126,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z180 1),(R Z4150 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1127,Z5401,Z1127,Z1127⟩,⟨Z2243,Z6318,Z2243,Z2243⟩,⟨(R u121 Z3036 121),(R (R Z7452 u30 30) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4388,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u124 Z1435 124),(R (R Z5522 u102 102) u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6610,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R u124 Z3295 124),(R Z7672 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4644,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1762 u106 106),(R Z5759 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,(R Z6870 u46 46),Z2667,Z2667⟩,⟨Z3500,(R (R Z7829 u46 46) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z5185,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2086 57),(R Z6070 u71 71),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2908 u119 119),(R Z7172 u64 64),(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨(R u78 Z268 78),Z4284,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1209 87),(R (R Z5427 u27 27) u91 91),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R Z2316 u46 46),Z6378,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 Z3096 124),Z7501,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4475 u102 102) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1498,Z5552,Z1498,Z1498⟩,⟨Z2496,(R Z6670 u64 64),Z2496,Z2496⟩,⟨Z3339,(R Z7714 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u79 (R Z752 u71 71) 79),Z4686,(R u79 (R Z752 u71 71) 79),(R u79 (R Z752 u71 71) 79)⟩,⟨(R u4 Z1825 4),Z5789,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2707 124),(R Z6934 u71 71),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),Z5333,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2162 u46 46),Z6146,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2933 121),(R Z7274 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4312,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u78 Z2378 78),(R Z6448 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7545 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4510 u102 102),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u79 Z1595 79),Z5576,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6727 u46 46) u71 71),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,(R Z7756 u30 30),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z799 78),Z5081,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1862 68),Z5817,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),(R (R Z7005 u46 46) u71 71),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1101 u30 30),(R Z5381 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2222,(R Z6232 u64 64),Z2222,Z2222⟩,⟨(R u57 Z2954 57),(R Z7387 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4352 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1325,(R (R Z5487 u27 27) u91 91),Z1325,Z1325⟩,⟨(R u79 Z2437 79),(R Z6518 u46 46),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3209,(R Z7639 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z683 78),(R Z4586 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1694 65),(R Z5685 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z6792 u64 64),Z2611,Z2611⟩,⟨Z3443,(R Z7791 u46 46),Z3443,Z3443⟩⟩,⟨⟨Z885,Z5108,Z885,Z885⟩,⟨(R Z1945 u46 46),Z5842,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2760 53),Z7042,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z944 87),Z5163,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R Z2052 u39 39),Z6006,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2884 u64 64),(R Z7134 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z192 1),Z4175,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R u87 Z1177 87) u119 119),Z5407,(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2264,(R Z6334 u46 46),Z2264,Z2264⟩,⟨(R u124 Z3084 124),(R Z7467 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u79 Z526 79),Z4396,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1464,(R Z5526 u102 102),Z1464,Z1464⟩,⟨Z2481,(R Z6626 u64 64),Z2481,Z2481⟩,⟨(R u124 Z3302 124),(R Z7682 u46 46),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u78 Z703 78),Z4652,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1787 u39 39),(R Z5767 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2679,(R Z6879 u46 46),Z2679,Z2679⟩,⟨Z3527,(R Z7837 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z5315 u27 27) u91 91) u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2102 57),(R (R Z6086 u46 46) u71 71),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2917 57),(R Z7201 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R Z306 u15 15) u23 23) u39 39),Z4290,(R (R (R Z306 u15 15) u23 23) u39 39),(R (R (R Z306 u15 15) u23 23) u39 39)⟩,⟨(R u87 Z1218 87),(R (R (R Z5445 u27 27) u91 91) u102 102),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2321,(R Z6398 u64 64),Z2321,Z2321⟩,⟨(R u124 Z3100 124),(R Z7508 u46 46),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4484 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1533,Z5558,Z1533,Z1533⟩,⟨Z2500,Z6682,Z2500,Z2500⟩,⟨Z3353,(R Z7728 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u79 (R Z756 u71 71) 79),Z4694,(R u79 (R Z756 u71 71) 79),(R u79 (R Z756 u71 71) 79)⟩,⟨(R u4 Z1833 4),Z5795,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),(R (R Z6958 u64 64) u71 71),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5355 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2195,(R Z6166 u64 64),Z2195,Z2195⟩,⟨(R u121 Z2937 121),(R Z7287 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4322 u27 27) u91 91) u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1291,(R (R Z5473 u27 27) u91 91),Z1291,Z1291⟩,⟨Z2401,Z6466,Z2401,Z2401⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7562 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4560 u106 106),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1614 32),(R (R Z5665 u102 102) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2573,Z6740,Z2573,Z2573⟩,⟨Z3412,(R Z7761 u30 30),Z3412,Z3412⟩⟩,⟨⟨Z833,(R (R (R Z5092 u27 27) u91 91) u106 106),Z833,Z833⟩,⟨(R u53 Z1879 53),Z5822,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),(R (R Z7021 u64 64) u71 71),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1110,Z5386,Z1110,Z1110⟩,⟨Z2228,(R Z6254 u30 30),Z2228,Z2228⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7394 u46 46) u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4362 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1330,(R (R Z5492 u27 27) u91 91),Z1330,Z1330⟩,⟨(R u103 Z2441 103),(R Z6538 u30 30),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3234 u64 64),(R Z7644 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4600,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1712,(R Z5689 u102 102),Z1712,Z1712⟩,⟨Z2632,(R Z6825 u46 46),Z2632,Z2632⟩,⟨Z3470,Z7797,Z3470,Z3470⟩⟩,⟨⟨Z895,(R (R Z5128 u102 102) u106 106),Z895,Z895⟩,⟨(R Z1950 u46 46),Z5848,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2780 117),Z7070,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z970,Z5168,Z970,Z970⟩,⟨(R u103 Z2062 103),(R Z6026 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2900,(R Z7148 u46 46),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z219 65),Z4187,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u119 119),Z5417,(R (R u87 (R Z1181 u71 71) 87) u119 119),(R (R u87 (R Z1181 u71 71) 87) u119 119)⟩,⟨(R u124 Z2274 124),(R Z6348 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3088 124),(R Z7479 u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4413,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1472 u30 30),(R Z5542 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2485,Z6642,Z2485,Z2485⟩,⟨Z3317,(R Z7687 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z735 79),Z4660,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u103 Z1797 103),(R Z5774 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2693,(R Z6883 u64 64),Z2693,Z2693⟩,⟨Z3546,(R Z7843 u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R (R Z5322 u27 27) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2126 121),(R (R Z6100 u64 64) u71 71),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),(R Z7237 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4296,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,(R (R (R Z5449 u27 27) u91 91) u102 102),Z1235,Z1235⟩,⟨Z2328,(R Z6410 u30 30),Z2328,Z2328⟩,⟨(R u124 Z3104 124),Z7520,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4488 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1544,Z5564,Z1544,Z1544⟩,⟨Z2504,(R Z6694 u46 46),Z2504,Z2504⟩,⟨Z3372,(R (R Z7737 u30 30) u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u32 Z778 32),Z4714,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1838 4),Z5801,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),(R (R Z6981 u64 64) u71 71),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3854,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5359 u102 102),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2207,Z6182,Z2207,Z2207⟩,⟨(R u121 Z2941 121),(R Z7333 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4334 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1311 u30 30),(R (R Z5477 u27 27) u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2413,Z6486,Z2413,Z2413⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7577 u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4570 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5671 u102 102) u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2585,(R Z6747 u64 64),Z2585,Z2585⟩,⟨Z3418,(R Z7766 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5096 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5827,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R (R u117 Z2752 117) u119 119),(R (R Z7030 u64 64) u71 71),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,Z5391,Z1116,Z1116⟩,⟨Z2235,(R Z6278 u46 46),Z2235,Z2235⟩,⟨(R u121 Z2981 121),Z7428,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z450,(R (R Z4367 u27 27) u91 91),Z450,Z450⟩,⟨Z1337,(R (R Z5497 u27 27) u91 91),Z1337,Z1337⟩,⟨(R u103 (R u79 Z2445 79) 103),(R (R Z6554 u30 30) u46 46),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3247,(R Z7649 u30 30),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z691 78),Z4616,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1726,(R Z5696 u102 102),Z1726,Z1726⟩,⟨Z2649,(R Z6842 u30 30),Z2649,Z2649⟩,⟨Z3477,(R Z7811 u64 64),Z3477,Z3477⟩⟩,⟨⟨Z903,(R Z5136 u102 102),Z903,Z903⟩,⟨(R (R u103 Z2024 103) u119 119),Z5856,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u117 Z2786 117),(R Z7081 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z5174,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2073,(R Z6046 u71 71),Z2073,Z2073⟩,⟨Z2904,(R Z7162 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z249 u14 14),(R Z4268 u102 102),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1196 32),(R (R Z5423 u27 27) u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u124 Z2285 124),(R Z6362 u30 30),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3092 124),(R (R Z7485 u46 46) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4417,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,(R Z5547 u106 106),Z1479,Z1479⟩,⟨Z2492,Z6654,Z2492,Z2492⟩,⟨Z3323,(R Z7701 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z743 79),Z4671,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u103 Z1808 103),(R Z5781 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2700 124),(R Z6910 u71 71),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3568,(R (R Z7850 u46 46) u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5328 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2157 u46 46),Z6122,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2929 57),(R (R Z7253 u30 30) u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4300,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1253 57),(R (R (R Z5464 u27 27) u91 91) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2344,Z6430,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7527 u30 30) u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z599,(R Z4498 u102 102),Z599,Z599⟩,⟨Z1553,Z5570,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6710 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3378,(R (R Z7750 u30 30) u46 46),Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4731,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u68 Z1854 68),Z5806,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2734 53),(R (R Z6995 u30 30) u71 71),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1082,(R Z5375 u106 106),Z1082,Z1082⟩,⟨Z2216,Z6214,Z2216,Z2216⟩,⟨(R u121 Z2945 121),(R (R Z7358 u30 30) u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4344 u27 27) u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1317,(R (R Z5482 u27 27) u91 91),Z1317,Z1317⟩,⟨(R u103 Z2432 103),Z6502,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3205,(R Z7611 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z679 78),(R Z4575 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1674 1),(R Z5680 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2607,(R Z6778 u64 64),Z2607,Z2607⟩,⟨Z3425,(R Z7778 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z873,(R (R Z5101 u27 27) u91 91),Z873,Z873⟩,⟨(R u117 Z1917 117),Z5837,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),(R Z7034 u71 71),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3679⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4126,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,Z5396,Z1123,Z1123⟩,⟨Z2239,Z6298,Z2239,Z2239⟩,⟨(R u57 Z3013 57),(R Z7443 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z464,(R Z4375 u102 102),Z464,Z464⟩,⟨Z1394,(R (R Z5502 u27 27) u91 91),Z1394,Z1394⟩,⟨Z2459,Z6570,Z2459,Z2459⟩,⟨(R Z3263 u119 119),(R Z7659 u64 64),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u78 Z695 78),Z4628,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1736,(R Z5704 u102 102),Z1736,Z1736⟩,⟨(R Z2662 u119 119),Z6857,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3491,(R Z7817 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z913,(R Z5150 u106 106),Z913,Z913⟩,⟨(R (R u103 (R Z2029 u71 71) 103) u119 119),Z5868,(R (R u103 (R Z2029 u71 71) 103) u119 119),(R (R u103 (R Z2029 u71 71) 103) u119 119)⟩,⟨(R u53 Z2808 53),(R Z7114 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z938 u23 23) u27 27),Z5157,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z2045,Z5986,Z2045,Z2045⟩,⟨(R Z2880 u64 64),(R Z7131 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z181 1),Z4156,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1128,Z5402,Z1128,Z1128⟩,⟨Z2247,Z6322,Z2247,Z2247⟩,⟨(R u121 Z3037 121),(R Z7457 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z493,Z4392,Z493,Z493⟩,⟨(R u124 Z1436 124),(R Z5523 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6614 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R u124 Z3296 124),(R Z7674 u46 46),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4648,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5760 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2669,(R Z6873 u64 64),Z2669,Z2669⟩,⟨Z3501,(R Z7832 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z5186,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2089 57),(R Z6074 u71 71),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2909 u119 119),(R Z7178 u30 30),(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R Z277 u102 102),Z4285,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u87 Z1211 87),(R (R Z5429 u27 27) u91 91),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2318 u46 46),Z6382,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u124 Z3097 124),(R Z7502 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4476 u102 102) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1499,Z5553,Z1499,Z1499⟩,⟨Z2497,(R Z6672 u64 64),Z2497,Z2497⟩,⟨Z3341,(R Z7719 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u79 (R Z753 u71 71) 79),Z4688,(R u79 (R Z753 u71 71) 79),(R u79 (R Z753 u71 71) 79)⟩,⟨(R u4 Z1827 4),Z5790,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2709 124),(R Z6940 u71 71),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3831,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),Z5336,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨(R u121 Z2934 121),(R Z7279 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4314 u27 27) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5469 u27 27) u91 91) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u78 Z2384 78),Z6450,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7553 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4512 u102 102),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5583,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6730 u64 64) u71 71),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3386,(R (R Z7758 u30 30) u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z814 1),Z5084,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1863 68),Z5818,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R (R Z7008 u64 64) u71 71),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1103,Z5382,Z1103,Z1103⟩,⟨Z2223,Z6234,Z2223,Z2223⟩,⟨(R u57 Z2955 57),(R Z7388 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4354 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1326,(R (R Z5488 u27 27) u91 91),Z1326,Z1326⟩,⟨(R u103 Z2438 103),Z6526,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3211,Z7640,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z684 78),(R Z4588 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1700 65),(R Z5686 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2621,Z6803,Z2621,Z2621⟩,⟨Z3445,(R (R Z7793 u46 46) u64 64),Z3445,Z3445⟩⟩,⟨⟨Z887,Z5111,Z887,Z887⟩,⟨(R Z1946 u46 46),Z5843,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2761 53),(R Z7043 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z950 87),Z5164,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z2053 u39 39),Z6010,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2885 u64 64),(R (R Z7136 u30 30) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4182,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R u87 (R Z1178 u71 71) 87) u119 119),Z5410,(R (R u87 (R Z1178 u71 71) 87) u119 119),(R (R u87 (R Z1178 u71 71) 87) u119 119)⟩,⟨(R Z2266 u60 60),Z6338,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3085 124),(R Z7473 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z532 79),Z4398,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1469 u30 30),(R Z5528 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2482,(R Z6628 u64 64),Z2482,Z2482⟩,⟨Z3304,(R Z7683 u46 46),Z3304,Z3304⟩⟩,⟨⟨(R u78 Z704 78),Z4656,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1788 u39 39),(R Z5768 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2690 u60 60),(R (R Z6880 u46 46) u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3530,(R (R Z7839 u46 46) u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2121 121),(R Z6090 u71 71),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),(R Z7226 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R Z307 u15 15) u23 23) u39 39),Z4291,(R (R (R Z307 u15 15) u23 23) u39 39),(R (R (R Z307 u15 15) u23 23) u39 39)⟩,⟨Z1221,(R (R (R Z5446 u27 27) u91 91) u102 102),Z1221,Z1221⟩,⟨Z2322,(R Z6400 u64 64),Z2322,Z2322⟩,⟨(R u124 Z3101 124),Z7510,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4485 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1534 78),Z5559,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2501,(R Z6686 u64 64),Z2501,Z2501⟩,⟨Z3355,(R (R Z7729 u46 46) u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u79 (R Z757 u71 71) 79),Z4702,(R u79 (R Z757 u71 71) 79),(R u79 (R Z757 u71 71) 79)⟩,⟨(R u4 Z1834 4),Z5796,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),(R (R Z6970 u64 64) u71 71),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3839,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5356 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2196,(R Z6168 u64 64),Z2196,Z2196⟩,⟨(R u121 Z2938 121),(R (R Z7289 u46 46) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4324 u27 27) u91 91) u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1296,(R (R Z5474 u27 27) u91 91),Z1296,Z1296⟩,⟨Z2402,Z6470,Z2402,Z2402⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7563 u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4564 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1623 32),(R (R Z5666 u102 102) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2576,Z6742,Z2576,Z2576⟩,⟨Z3413,(R (R Z7762 u30 30) u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5093 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1881 53),Z5823,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2749 117),(R (R Z7023 u46 46) u71 71),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1113,Z5388,Z1113,Z1113⟩,⟨Z2230,Z6262,Z2230,Z2230⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7397 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4364 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,(R (R Z5493 u27 27) u91 91),Z1331,Z1331⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6542 u30 30),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨(R Z3235 u64 64),(R Z7646 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z688 78),Z4604,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1717,(R Z5691 u102 102),Z1717,Z1717⟩,⟨Z2634,(R Z6828 u64 64),Z2634,Z2634⟩,⟨Z3471,Z7801,Z3471,Z3471⟩⟩,⟨⟨Z897,(R Z5130 u102 102),Z897,Z897⟩,⟨(R u103 Z2004 103),Z5849,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2781 117),Z7071,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z5170,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2064 103),(R Z6028 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2901,(R Z7151 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R Z225 u71 71),Z4188,(R Z225 u71 71),(R Z225 u71 71)⟩,⟨Z1182,(R (R (R Z5419 u27 27) u91 91) u102 102),Z1182,Z1182⟩,⟨Z2275,Z6350,Z2275,Z2275⟩,⟨(R u124 Z3089 124),(R Z7482 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4414,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1474,(R Z5543 u106 106),Z1474,Z1474⟩,⟨Z2487,Z6646,Z2487,Z2487⟩,⟨Z3318,(R Z7689 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z737 79),Z4666,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1799,(R Z5775 u106 106),Z1799,Z1799⟩,⟨(R u124 Z2694 124),(R Z6890 u71 71),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3550,(R (R Z7845 u46 46) u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5323 u27 27) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2128 121),Z6110,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),(R Z7244 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4297,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5450 u27 27) u91 91) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,Z6418,Z2332,Z2332⟩,⟨Z3105,(R Z7521 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u68 Z590 68),(R Z4490 u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1545 78),Z5565,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2505,(R (R Z6698 u46 46) u64 64),Z2505,Z2505⟩,⟨Z3373,(R (R Z7740 u30 30) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4716,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1848 68),Z5802,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R (R Z6988 u46 46) u71 71),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3615⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3861,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),(R Z5361 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2210,(R Z6194 u30 30),Z2210,Z2210⟩,⟨(R u121 Z2942 121),(R Z7339 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4335 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1313 u30 30),(R (R Z5479 u27 27) u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6490 u64 64),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3197,Z7586,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z638 79),(R Z4572 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5672 u102 102),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2598,(R Z6754 u30 30),Z2598,Z2598⟩,⟨Z3420,(R (R Z7767 u30 30) u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5097 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5830,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2753,(R (R Z7031 u46 46) u71 71),Z2753,Z2753⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1117,Z5392,Z1117,Z1117⟩,⟨Z2236,Z6286,Z2236,Z2236⟩,⟨Z2999,(R Z7430 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z456,(R (R Z4368 u27 27) u91 91),Z456,Z456⟩,⟨Z1338,(R (R Z5498 u27 27) u91 91),Z1338,Z1338⟩,⟨(R u79 Z2446 79),(R Z6562 u30 30),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3258 u119 119),(R Z7650 u30 30),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u78 Z692 78),Z4620,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1729,(R Z5697 u102 102),Z1729,Z1729⟩,⟨Z2659,(R Z6845 u30 30),Z2659,Z2659⟩,⟨Z3481,(R Z7812 u46 46),Z3481,Z3481⟩⟩,⟨⟨Z905,(R Z5137 u102 102),Z905,Z905⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u119 119),Z5858,(R (R u103 (R Z2026 u71 71) 103) u119 119),(R (R u103 (R Z2026 u71 71) 103) u119 119)⟩,⟨(R u117 Z2788 117),Z7083,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z5176,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2076,(R Z6050 u71 71),Z2076,Z2076⟩,⟨Z2905,(R Z7166 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R Z250 u14 14),(R Z4275 u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1197 32),(R (R Z5424 u27 27) u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u124 Z2287 124),(R Z6364 u30 30),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3093 124),(R Z7487 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4419,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1495,(R Z5549 u106 106),Z1495,Z1495⟩,⟨Z2493,(R Z6658 u46 46),Z2493,Z2493⟩,⟨Z3325,Z7703,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),Z4672,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,(R Z5782 u106 106),Z1815,Z1815⟩,⟨(R u124 Z2701 124),(R (R Z6916 u64 64) u71 71),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3570,(R (R Z7851 u46 46) u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3826,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,(R Z5330 u106 106),Z1018,Z1018⟩,⟨(R Z2159 u46 46),Z6126,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2930 121),(R Z7254 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4306,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z5465 u27 27) u91 91) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2345,(R Z6434 u46 46),Z2345,Z2345⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7530 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z618,(R Z4500 u102 102),Z618,Z618⟩,⟨(R u32 Z1557 32),Z5571,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6712 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3380,(R (R Z7753 u30 30) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z791 79),Z4732,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1857 68),Z5810,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R (R (R Z6997 u30 30) u46 46) u71 71),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3621⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,(R Z5376 u106 106),Z1088,Z1088⟩,⟨Z2217,(R Z6218 u46 46),Z2217,Z2217⟩,⟨(R u57 Z2951 57),(R (R Z7361 u30 30) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4346 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1319,(R (R Z5483 u27 27) u91 91),Z1319,Z1319⟩,⟨(R u79 Z2434 79),Z6506,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3206,(R Z7619 u46 46),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z680 78),(R Z4576 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1680,(R Z5681 u102 102),Z1680,Z1680⟩,⟨Z2608,Z6781,Z2608,Z2608⟩,⟨Z3427,(R Z7786 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z877,(R Z5105 u106 106),Z877,Z877⟩,⟨Z1928,Z5838,Z1928,Z1928⟩,⟨(R u53 Z2757 53),(R (R Z7035 u64 64) u71 71),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4130 u27 27) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,Z5397,Z1124,Z1124⟩,⟨Z2240,Z6302,Z2240,Z2240⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7445 u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4376 u102 102),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1405 32),(R (R Z5504 u27 27) u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2461,(R Z6600 u64 64),Z2461,Z2461⟩,⟨(R u124 Z3291 124),(R Z7663 u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z696 78),Z4632,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1741,(R Z5707 u102 102),Z1741,Z1741⟩,⟨Z2663,(R Z6859 u46 46),Z2663,Z2663⟩,⟨Z3493,Z7821,Z3493,Z3493⟩⟩,⟨⟨Z914,(R Z5152 u106 106),Z914,Z914⟩,⟨Z2030,(R Z5954 u71 71),Z2030,Z2030⟩,⟨(R u53 Z2817 53),(R Z7117 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3732⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31514 ok31514)
