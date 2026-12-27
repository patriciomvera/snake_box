import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s20525 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 8855473078959908634670) (lf 155659) (lf 155659)) (node (lf 8707709976289488437388) (lf 7010609512704666730528) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8117540287063797563540) (lf 8523800663)) (node (node (lf 3288604689) (lf 6789095450437302304780) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424645268) (lf 990899682778054716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1558297154224275530) (lf 3293455)) (node (node (lf 10805780629) (lf 7305703364793423233038) (lf 10805780629) (lf 10805780629)) (lf 1450145) (lf 16443580613) (lf 3318163)) (node (node (lf 1035923583082487970) (lf 7969714098252183502870) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 16040730823) (lf 8523735087) (lf 136351522422836))) (node (node (node (lf 598057) (lf 139654620758136) (lf 598057) (lf 598057)) (node (lf 8781505959783715618958) (lf 1044956070567280672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 119311441748167) (lf 136905775456441)) (node (node (lf 1812127763) (lf 990879888347234316) (lf 1812127763) (lf 1812127763)) (node (lf 11584825526706189451290) (lf 8560226106682844512324) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123709890978005) (lf 3260709)) (node (node (lf 2214813717) (lf 6493947549655459119124) (lf 2214813717) (lf 2214813717)) (lf 1468229558448218178) (lf 135805324288167) (lf 3482023)) (node (node (lf 11342766245) (lf 7305631313796454940698) (lf 11342766245) (lf 11342766245)) (lf 7583965257) (lf 16175194321) (lf 136351925076026))) (node (node (node (lf 10403029131) (lf 138003474677808) (lf 10403029131) (lf 10403029131)) (node (lf 11879686289) (lf 990895283255083046) (lf 11879686289) (lf 11879686289)) (lf 9076770979996205891734) (lf 3113076)) (node (node (lf 99516071190675) (lf 7674692288364302270476) (lf 99516071190675) (lf 99516071190675)) (lf 4094124077) (lf 140202699612375) (lf 3359035)) (node (node (lf 123156108083344) (lf 7969714097152671875092) (lf 123156108083344) (lf 123156108083344)) (lf 5973286981) (lf 16712016103) (lf 3359103)) (node (node (lf 11611234443) (lf 990893083426488346) (lf 11611234443) (lf 11611234443)) (lf 6107619411) (lf 811059) (lf 136354475212896))) (node (node (node (lf 11543904397) (lf 6124985642184786214924) (lf 11543904397) (lf 11543904397)) (node (lf 64325255864341) (lf 7305793455477668479024) (lf 64325255864341) (lf 64325255864341)) (lf 123709622509769) (lf 2089185)) (node (node (lf 14362534034) (lf 990873291411587086) (lf 14362534034) (lf 14362534034)) (lf 174830805049390) (lf 15101321433) (lf 3260753)) (node (node (lf 99517145063587) (lf 990895282047123476) (lf 99517145063587) (lf 99517145063587)) (lf 745547) (lf 1941707) (lf 98967723868206)) (node (node (lf 95119232770189) (lf 6789149504627947126816) (lf 95119232770189) (lf 95119232770189)) (lf 119311307530437) (lf 8121131093) (lf 8855274919476792344620)))) (node (node (node (node (lf 548883) (lf 8855274923874838855732) (lf 548883) (lf 548883)) (node (lf 26941189316623) (lf 8191201133424225517600) (lf 26941189316623) (lf 26941189316623)) (lf 9003002018649834291348) (lf 17114783959)) (node (node (lf 10805715087) (lf 7674539165976971395084) (lf 10805715087) (lf 10805715087)) (node (lf 11511308765289616048152) (lf 990910677894496316) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 122610379350227) (lf 3293461)) (node (node (lf 14563942553) (lf 990896381156114446) (lf 14563942553) (lf 14563942553)) (lf 13356277955) (lf 134156258181316) (lf 3514795)) (node (node (lf 1384489) (lf 990893083158052886) (lf 1384489) (lf 1384489)) (lf 14966939847) (lf 17114718439) (lf 1785946))) (node (node (node (lf 1646737) (lf 8855401042256591503444) (lf 1646737) (lf 1646737)) (node (lf 62125695672361) (lf 990893084097576996) (lf 62125695672361) (lf 62125695672361)) (lf 122610110881943) (lf 16712114361)) (node (node (lf 12013707411) (lf 7010510422517748121612) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 8560262142076933308496) (lf 103916399583387) (lf 103916399583387)) (lf 15034196180) (lf 3457325)) (node (node (lf 4093861909) (lf 7305604288900155785236) (lf 4093861909) (lf 4093861909)) (lf 14430052551) (lf 1108016365787996326) (lf 3252619)) (node (node (lf 12416524453) (lf 8560009910810986151962) (lf 12416524453) (lf 12416524453)) (lf 12396716473473078722576) (lf 16175177905) (lf 126458065109076))) (node (node (node (lf 11476787339) (lf 138004280344680) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 999920074696146982) (lf 16174686353) (lf 16174686353)) (lf 53332287348821) (lf 2089087)) (node (node (lf 116558434312338) (lf 8560136003903971360780) (lf 116558434312338) (lf 116558434312338)) (lf 499765) (lf 1843297) (lf 3350935)) (node (node (lf 11476967587) (lf 6936723450620822208532) (lf 11476967587) (lf 11476967587)) (lf 7047159881) (lf 16175145161) (lf 3506559)) (node (node (lf 12550758563) (lf 7969840201240773361690) (lf 12550758563) (lf 12550758563)) (lf 14295916691) (lf 2056437) (lf 136355548954736))) (node (node (node (lf 96216999387275) (lf 7010429357724455305228) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915996995733) (lf 990910677089189936) (lf 103915996995733) (lf 103915996995733)) (lf 123709622493385) (lf 139654621692128)) (node (node (lf 3825410071) (lf 6936669404126758780942) (lf 3825410071) (lf 3825410071)) (lf 140200551866543) (lf 123709890961569) (lf 3424599)) (node (node (lf 12148056227) (lf 990899680093700116) (lf 12148056227) (lf 12148056227)) (lf 1663115) (lf 1958059) (lf 117659421818926)) (node (node (lf 130304007577765) (lf 6936768493214165762080) (lf 130304007577765) (lf 130304007577765)) (lf 117112149942421) (lf 7852433461) (lf 7822230230848925761582)))) (node (node (node (node (lf 1597579) (lf 139650460008506) (lf 1597579) (lf 1597579)) (node (lf 97318524510351) (lf 7674728328156437577760) (lf 97318524510351) (lf 97318524510351)) (lf 48934106488855) (lf 66527500640313)) (node (node (lf 11879456909) (lf 6125039685380314759180) (lf 11879456909) (lf 11879456909)) (node (lf 12416622745) (lf 8560181067388035842110) (lf 12416622745) (lf 12416622745)) (lf 121510733373595) (lf 3277079)) (node (node (lf 6107389979) (lf 990906276760911886) (lf 6107389979) (lf 6107389979)) (lf 945866985711370435) (lf 1892455) (lf 3178857)) (node (node (lf 7046766631) (lf 990906277297782806) (lf 7046766631) (lf 7046766631)) (lf 16040845455) (lf 17114718383) (lf 2031736))) (node (node (node (lf 109962438312080) (lf 138003474448404) (lf 109962438312080) (lf 109962438312080)) (node (lf 11216124826914660876304) (lf 1044956070835716132) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 122609976631495) (lf 16712016089)) (node (node (lf 14161207443) (lf 7674638245168773726220) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 1044956074325377112) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 69825498701911) (lf 3260721)) (node (node (lf 4093911053) (lf 8559982885914686996500) (lf 4093911053) (lf 4093911053)) (lf 15503909063) (lf 1908841) (lf 3187075)) (node (node (lf 8560118009301034123428) (lf 7969741122048971030554) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15101206673) (lf 8892402629997261095088) (lf 119861129461846))) (node (node (node (lf 7453250302387237781643) (lf 6493893502061884063756) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550840499) (lf 7231970450385677025328) (lf 12550840499) (lf 12550840499)) (lf 66526963769417) (lf 1720444884026638398)) (node (node (lf 152833727062034) (lf 990910674673270796) (lf 152833727062034) (lf 152833727062034)) (lf 103916399665325) (lf 53332287299617) (lf 3293509)) (node (node (lf 12013887651) (lf 8191147083631627206676) (lf 12013887651) (lf 12013887651)) (lf 15638012103) (lf 9150666052579047833768) (lf 102266124582956)) (node (node (lf 26941055082509) (lf 990896381961420826) (lf 26941055082509) (lf 26941055082509)) (lf 14698569923) (lf 2023635) (lf 95669054717996))) (node (node (node (lf 1187857) (lf 8191020978444014092300) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 990899682509619256) (lf 134702591025317) (lf 134702591025317)) (lf 136904298930329) (lf 3178761)) (node (node (lf 5972893717) (lf 6493974567954688507918) (lf 5972893717) (lf 5972893717)) (lf 1564857) (lf 15101272273) (lf 3277145)) (node (node (lf 810742502202319010) (lf 1044956069761974292) (lf 810742502202319010) (lf 810742502202319010)) (lf 182524299526212) (lf 1126030764565676202) (lf 136351119769646)) (node (node (lf 130304812884133) (lf 990888685782564896) (lf 130304812884133) (lf 130304812884133)) (lf 134704738771141) (lf 2007253) (lf 119858445107246)))) (node (node (node (node (lf 106663500726410) (lf 126458467762266) (lf 106663500726410) (lf 106663500726410)) (node (lf 7010555477762724118670) (lf 7969930276531855818784) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 103367511432038939215151174) (lf 16712130793)) (node (node (lf 14027202705) (lf 7010483400919983849484) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 7674737355146901635140) (lf 1531963) (lf 1531963)) (lf 9224371956933029675210) (lf 3178785)) (node (node (lf 119857170497674) (lf 6936651393026784149524) (lf 119857170497674) (lf 119857170497674)) (lf 14295834821) (lf 108203214782563297027211302) (lf 3457387)) (node (node (lf 3825606697) (lf 6493974574551758274586) (lf 3825606697) (lf 3825606697)) (lf 1071978771065159822) (lf 1657386792662138960) (lf 119859250413626))) (node (node (node (lf 2885787659) (lf 120957017284640) (lf 2885787659) (lf 2885787659)) (node (lf 11879702673) (lf 8560081975002093977638) (lf 11879702673) (lf 11879702673)) (lf 135804653068439) (lf 9187586568371679461560)) (node (node (lf 1220629) (lf 6936804511016068513804) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 15101321435) (lf 3211577)) (node (node (lf 1318945) (lf 6936696429023057936404) (lf 1318945) (lf 1318945)) (lf 5436416071) (lf 66528037642281) (lf 3416479)) (node (node (lf 3959808043) (lf 7674638252865355120666) (lf 3959808043) (lf 3959808043)) (lf 1080987069898621072) (lf 974947) (lf 139652339056726))) (node (node (node (lf 94567664820362) (lf 7674485122781442850828) (lf 94567664820362) (lf 94567664820362)) (node (lf 12550824083) (lf 990895283926171696) (lf 12550824083) (lf 12550824083)) (lf 123709622509781) (lf 17114587327)) (node (node (lf 118207768879251) (lf 6051198666989325418510) (lf 118207768879251) (lf 118207768879251)) (lf 69823216705583) (lf 123710025212121) (lf 3260743)) (node (node (lf 29140078370853) (lf 8191183112428646236180) (lf 29140078370853) (lf 29140078370853)) (lf 14564335817) (lf 811083) (lf 126455380754476)) (node (node (lf 11068316684945203691532) (lf 999920073890840602) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 48933972254741) (lf 1728691) (lf 7896017206044386557996))) (node (node (node (lf 5435957263) (lf 990874390789013516) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 1044956072177893432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9150562459341049888920) (lf 3326217)) (node (node (lf 10268893333) (lf 7305649321597894688782) (lf 10268893333) (lf 10268893333)) (lf 1548465) (lf 843875) (lf 3391835)) (node (node (lf 1324114368627277863) (lf 6493974572352735019030) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 14027415751) (lf 7584211047) (lf 119858847760436)) (node (node (lf 8707709976289488486564) (lf 7969822190140798730272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 121510330671253) (lf 8523817079) (lf 9150422825756193669166))))) (node (node (node (node (node (lf 286731) (lf 126455917625396) (lf 286731) (lf 286731)) (node (lf 1433647) (lf 7674692299359418548256) (lf 1433647) (lf 1433647)) (lf 9003002018649834406036) (lf 16712130791)) (node (node (lf 5436088337) (lf 6936669403027247153164) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 7969930291925018607676) (lf 1515577) (lf 1515577)) (lf 1558297154224275482) (lf 3178773)) (node (node (lf 12416393365) (lf 7674638246268285353998) (lf 12416393365) (lf 12416393365)) (lf 855787295642878112) (lf 16443580581) (lf 3375457)) (node (node (lf 126455112851618) (lf 990879889018322966) (lf 126455112851618) (lf 126455112851618)) (lf 14027382927) (lf 16175194343) (lf 1523770))) (node (node (node (lf 1188989886728962064) (lf 9150539925943575281722) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 8781505959233624260750) (lf 6936768495413189017636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 119311441748119) (lf 136905775325369)) (node (node (lf 3422773267) (lf 8191075021639542636556) (lf 3422773267) (lf 3422773267)) (node (lf 105016045559963) (lf 8560262135479863541828) (lf 105016045559963) (lf 105016045559963)) (lf 123160135155924) (lf 3162407)) (node (node (lf 2214813709) (lf 6789095454835348815892) (lf 2214813709) (lf 2214813709)) (lf 12027736550504451858498) (lf 128108608413863) (lf 3359091)) (node (node (lf 11879653543) (lf 7674566195271317061658) (lf 11879653543) (lf 11879653543)) (lf 7584096337) (lf 16175194289) (lf 139650460008506))) (node (node (node (lf 11476770955) (lf 138003474743352) (lf 11476770955) (lf 11476770955)) (node (lf 16174686381) (lf 990896382766727206) (lf 16174686381) (lf 16174686381)) (lf 9076798002144061472918) (lf 25502318652)) (node (node (lf 117110136283283) (lf 7969840193544191967244) (lf 117110136283283) (lf 117110136283283)) (lf 499771) (lf 17114587355) (lf 3391803)) (node (node (lf 2617548835) (lf 990879888884105236) (lf 2617548835) (lf 2617548835)) (lf 7047028805) (lf 15638257833) (lf 3383707)) (node (node (lf 11745452195) (lf 7010609509406131847194) (lf 11745452195) (lf 11745452195)) (lf 14430150867) (lf 679987) (lf 139653010145376))) (node (node (node (lf 148435143614474) (lf 6493920523659648335884) (lf 148435143614474) (lf 148435143614474)) (node (lf 101716973740197) (lf 8560172052492199690288) (lf 101716973740197) (lf 101716973740197)) (lf 123709622509721) (lf 2040049)) (node (node (lf 1253401) (lf 6493929531958414721038) (lf 1253401) (lf 1253401)) (lf 12819325103) (lf 123710025179297) (lf 3342673)) (node (node (lf 11342749859) (lf 8191201126827155750932) (lf 11342749859) (lf 11342749859)) (lf 6107521091) (lf 1941675) (lf 1425454)) (node (node (lf 103915460059277) (lf 6936723457217891975200) (lf 103915460059277) (lf 103915460059277)) (lf 119311307530389) (lf 8121131061) (lf 9372026947921477763116)))) (node (node (node (node (lf 548899) (lf 9150539922645040398388) (lf 548899) (lf 548899)) (node (lf 34637904994319) (lf 8560136014899087638560) (lf 34637904994319) (lf 34637904994319)) (lf 1761367) (lf 16577781975)) (node (node (lf 11879456911) (lf 7969687071156861091852) (lf 11879456911) (lf 11879456911)) (node (lf 1405189058262794264) (lf 8191327249606954909756) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 122610379350219) (lf 3162391)) (node (node (lf 14564139161) (lf 7305793436785970806798) (lf 14564139161) (lf 14564139161)) (lf 13624713411) (lf 134156258181284) (lf 3359079)) (node (node (lf 2751782949) (lf 990895282181341206) (lf 2751782949) (lf 2751782949)) (lf 14966939791) (lf 1958119) (lf 1835104))) (node (node (node (lf 1384601) (lf 9372026969911710318676) (lf 1384601) (lf 1384601)) (node (lf 62125695672337) (lf 990895283120865316) (lf 62125695672337) (lf 62125695672337)) (lf 135804250415303) (lf 136905641238745)) (node (node (lf 14161191059) (lf 7969741114352389636108) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 999920077514719312) (lf 105015911276699) (lf 105015911276699)) (lf 1826911) (lf 3457327)) (node (node (lf 4093861901) (lf 7674539170375017906196) (lf 4093861901) (lf 4093861901)) (lf 14430036163) (lf 1071984270166769830) (lf 3408249)) (node (node (lf 15637749925) (lf 990882088310046746) (lf 15637749925) (lf 15637749925)) (lf 15101206729) (lf 16175145169) (lf 131955623329876))) (node (node (node (lf 13624270987) (lf 5903597691702104670220) (lf 13624270987) (lf 13624270987)) (node (lf 8855234388183685070992) (lf 6936804530807277813808) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 66526426882133) (lf 1720444884563640414)) (node (node (lf 116560313360530) (lf 990896381021896716) (lf 116560313360530) (lf 116560313360530)) (lf 499757) (lf 53332690018385) (lf 3178821)) (node (node (lf 12013838499) (lf 7010510426915794632724) (lf 12013838499) (lf 12013838499)) (lf 13490512069) (lf 16175145129) (lf 95669054717996)) (node (node (lf 12550758539) (lf 990895282449776666) (lf 12550758539) (lf 12550758539)) (lf 14698602707) (lf 2007251) (lf 139654083887216))) (node (node (node (lf 11745239183) (lf 7674512144379207122956) (lf 11745239183) (lf 11745239183)) (node (lf 99517816152213) (lf 999920075367235632) (lf 99517816152213) (lf 99517816152213)) (lf 123709622493337) (lf 3416479)) (node (node (lf 5972893719) (lf 7010456380421731205134) (lf 5972893719) (lf 5972893719)) (lf 139650796044462) (lf 15101305041) (lf 3178841)) (node (node (lf 99517413531813) (lf 990900779605344276) (lf 99517413531813) (lf 99517413531813)) (lf 14698504387) (lf 2056395) (lf 123156980039726)) (node (node (lf 103915728511117) (lf 7305703374689027883040) (lf 103915728511117) (lf 103915728511117)) (lf 121510599237829) (lf 2040053) (lf 8855247898978539700270)))) (node (node (node (node (lf 1335443) (lf 119861129461846) (lf 1335443) (lf 1335443)) (node (lf 131403519221903) (lf 7969876233336327274528) (lf 131403519221903) (lf 131403519221903)) (lf 47834326425623) (lf 13872496543863466164312)) (node (node (lf 14026940557) (lf 6493974566855176880140) (lf 14026940557) (lf 14026940557)) (node (lf 16711622837) (lf 990906279982137406) (lf 16711622837) (lf 16711622837)) (lf 122610245066955) (lf 3293463)) (node (node (lf 120409073868947) (lf 990910674807488526) (lf 120409073868947) (lf 120409073868947)) (lf 1613893) (lf 57731273252903) (lf 3211625)) (node (node (lf 3288670245) (lf 990910675344359446) (lf 3288670245) (lf 3288670245)) (lf 1071978771065159878) (lf 1958063) (lf 2080894))) (node (node (node (lf 1138699) (lf 138003474464790) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 6789194543922755797030) (lf 11879702701) (lf 11879702701)) (lf 122609976631447) (lf 16712016057)) (node (node (lf 12013756563) (lf 7969786150348663422988) (lf 12013756563) (lf 12013756563)) (lf 9224227824150619963546) (lf 69825364451415) (lf 3309873)) (node (node (lf 4093812749) (lf 6125039689778361270292) (lf 4093812749) (lf 4093812749)) (lf 1035945575462789314) (lf 66528037642343) (lf 3219847)) (node (node (lf 1400875) (lf 990883187821690906) (lf 1400875) (lf 1400875)) (lf 16174948497) (lf 974965) (lf 126458199326806))) (node (node (node (lf 1155085) (lf 6936615359831718608908) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 7305757426680649449520) (lf 12148170915) (lf 12148170915)) (lf 103971162662587912732344344) (lf 17114783967)) (node (node (lf 1252047977019793426) (lf 999920072951316492) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 12685058221) (lf 1585320401457315920) (lf 3342661)) (node (node (lf 801734203301724323) (lf 6936804515414115024916) (lf 801734203301724323) (lf 801734203301724323)) (lf 14027399365) (lf 909411) (lf 116559775957036)) (node (node (lf 33538393350157) (lf 990900780007997466) (lf 33538393350157) (lf 33538393350157)) (lf 14698569875) (lf 2023603) (lf 6862972516317008347180))) (node (node (node (lf 1140973581) (lf 8559955859918876213260) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025301) (lf 990906279579484216) (lf 134702591025301) (lf 134702591025301)) (lf 9150593986187843240136) (lf 3227913)) (node (node (lf 3825475609) (lf 6936696425724523053070) (lf 3825475609) (lf 3825475609)) (lf 1564849) (lf 15101272225) (lf 3293529)) (node (node (lf 1368103) (lf 5903651740395191353366) (lf 1368103) (lf 1368103)) (lf 182524299526156) (lf 1974509) (lf 1474612)) (node (node (lf 130303739076749) (lf 8191147090228696973344) (lf 130303739076749) (lf 130303739076749)) (lf 119311307415701) (lf 2007221) (lf 123156980039726)))) (node (node (node (node (lf 335889) (lf 136354072559706) (lf 335889) (lf 335889)) (node (lf 8781505959783715651750) (lf 990906277968871456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 103367511432038939215151126) (lf 16712130777)) (node (node (lf 7674638256168252850316) (lf 7305631306099873546252) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11584834534455804051498) (lf 7969885260326791331908) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 9224371956933029675162) (lf 3244321)) (node (node (lf 119859250946194) (lf 990874391325884436) (lf 119859250946194) (lf 119859250946194)) (lf 116561655931074) (lf 135805726957799) (lf 3285391)) (node (node (lf 7046832169) (lf 6789122479731647971354) (lf 7046832169) (lf 7046832169)) (lf 1071978771065127054) (lf 1657386792662138928) (lf 123157785346106))) (node (node (node (lf 5033271307) (lf 138003474546720) (lf 5033271307) (lf 5033271307)) (node (lf 16174686383) (lf 7674674288259443916838) (lf 16174686383) (lf 16174686383)) (lf 9076798002144061571270) (lf 2089211)) (node (node (lf 5704458261) (lf 990893082486964236) (lf 5704458261) (lf 5704458261)) (lf 4094124085) (lf 15101321431) (lf 3227961)) (node (node (lf 6509830161) (lf 7010483405318030360596) (lf 6509830161) (lf 6509830161)) (lf 5973286983) (lf 13282196222757367775272) (lf 3441021)) (node (node (lf 11745468587) (lf 7969786158045244817434) (lf 11745468587) (lf 11745468587)) (lf 1728595) (lf 974931) (lf 123159932829786))) (node (node (node (lf 9664831626) (lf 990869992742436876) (lf 9664831626) (lf 9664831626)) (node (lf 1482805) (lf 8191201142220318539824) (lf 1482805) (lf 1482805)) (lf 119311441764553) (lf 9408965512754617893054)) (node (node (lf 10201784466) (lf 6124985643284297842702) (lf 10201784466) (lf 10201784466)) (lf 174826577149998) (lf 15101321437) (lf 3342663)) (node (node (lf 10773132750418941878306) (lf 7010609506107596963860) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 15638077641) (lf 614443) (lf 131952938975276)) (node (node (lf 11068316686594672459788) (lf 1044956070164627482) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 12544308436063486623812) (lf 1126035163149123762) (lf 8264952087519248678956))) (node (node (node (lf 2214731789) (lf 5903651734897633214476) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759956) (lf 990896384243122236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9150593986187843141784) (lf 3162383)) (node (node (lf 10805780631) (lf 990883187016384526) (lf 10805780631) (lf 10805780631)) (lf 1548449) (lf 16443613417) (lf 3490139)) (node (node (lf 127005338443943) (lf 6789122477532624715798) (lf 127005338443943) (lf 127005338443943)) (lf 14966989003) (lf 8523751535) (lf 123157382692916)) (node (node (lf 8707655931444491223180) (lf 990893083829141536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 134705007206549) (lf 8121147495) (lf 7896161322331974303790))))) (node (node (node (node (node (lf 548875) (lf 139650057355316) (lf 548875) (lf 548875)) (node (lf 26941189349415) (lf 7969840204539308245024) (lf 26941189349415) (lf 26941189349415)) (lf 9002984002601856041108) (lf 16712130775)) (node (node (lf 5436219409) (lf 7010456379322219577356) (lf 5436219409) (lf 5436219409)) (node (lf 66524279119913) (lf 990906279847919676) (lf 66524279119913) (lf 66524279119913)) (lf 1558297154224209946) (lf 3195157)) (node (node (lf 14563877013) (lf 990888684574605326) (lf 14563877013) (lf 14563877013)) (lf 4765294659) (lf 15637979301) (lf 3408225)) (node (node (lf 126455515512999) (lf 6936768487716607623190) (lf 126455515512999) (lf 126455515512999)) (lf 16040845521) (lf 1974511) (lf 1736788))) (node (node (node (lf 1253521) (lf 9371954898024021098554) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 990888686051000356) (lf 1450033) (lf 1450033)) (lf 122610110881991) (lf 16712114409)) (node (node (lf 10134659219) (lf 8560009903114404757516) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 990910678565584966) (lf 103916399648939) (lf 103916399648939)) (lf 15034196186) (lf 3227943)) (node (node (lf 4093911067) (lf 6936669407425293664276) (lf 4093911067) (lf 4093911067)) (lf 1468229559387750471) (lf 135805189808295) (lf 3424627)) (node (node (lf 12416524455) (lf 7969714100451206758426) (lf 12416524455) (lf 12416524455)) (lf 7583965201) (lf 16175177961) (lf 117661971955796))) (node (node (node (lf 13624254603) (lf 138003474776124) (lf 13624254603) (lf 13624254603)) (node (lf 132503030833297) (lf 990906278371524646) (lf 132503030833297) (lf 132503030833297)) (lf 9076798001593970114710) (lf 25502318652)) (node (node (lf 117110136316053) (lf 990895281510252556) (lf 117110136316053) (lf 117110136316053)) (lf 4094074925) (lf 17114587351) (lf 3162431)) (node (node (lf 2886000675) (lf 8191075026037589147668) (lf 2886000675) (lf 2886000675)) (lf 5973352521) (lf 132506789404841) (lf 3408255)) (node (node (lf 12550791339) (lf 7231970438291049119770) (lf 12550791339) (lf 12550791339)) (lf 14698586323) (lf 13651122103079349665842) (lf 136354877866086))) (node (node (node (lf 1215997189231337482) (lf 6789068428839538032652) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 101716973740181) (lf 8560181059691454447664) (lf 101716973740181) (lf 101716973740181)) (lf 136903762043081) (lf 2040033)) (node (node (lf 1677910037) (lf 5903651735997144842254) (lf 1677910037) (lf 1677910037)) (lf 17114325179) (lf 123709890961617) (lf 3424597)) (node (node (lf 99517413499043) (lf 8560136008302017871892) (lf 99517413499043) (lf 99517413499043)) (lf 1663171) (lf 2056431) (lf 102266258800686)) (node (node (lf 103915728511141) (lf 990883188224344096) (lf 103915728511141) (lf 103915728511141)) (lf 121510330785989) (lf 958549) (lf 98967723868206)))) (node (node (node (node (lf 1204363) (lf 123157785346106) (lf 1204363) (lf 1204363)) (node (lf 34637770711055) (lf 990896382364074016) (lf 34637770711055) (lf 34637770711055)) (lf 52232775721031) (lf 1144050661371723990)) (node (node (lf 14026940559) (lf 990876589812301836) (lf 14026940559) (lf 14026940559)) (node (lf 11511308765289616048152) (lf 999920076172542012) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 122610379350171) (lf 3211543)) (node (node (lf 7969822190145161576596) (lf 8560172033800502018062) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 14161584323) (lf 134155989450916) (lf 3424615)) (node (node (lf 3288670247) (lf 990896381692985366) (lf 3288670247) (lf 3288670247)) (lf 16040845511) (lf 16040911023) (lf 1884262))) (node (node (node (lf 1646745) (lf 138003474382860) (lf 1646745) (lf 1646745)) (node (lf 11215841098488869093392) (lf 990899681167441956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119311441649815) (lf 136905641238713)) (node (node (lf 10403111059) (lf 6789194529629104635916) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 1044956073788506192) (lf 105015911211163) (lf 105015911211163)) (lf 53332690034775) (lf 3178801)) (node (node (lf 2214764557) (lf 7969687075554907602964) (lf 2214764557) (lf 2214764557)) (lf 15503777987) (lf 1108013067185733798) (lf 3424633)) (node (node (lf 15637815465) (lf 6936723453919357091866) (lf 15637815465) (lf 15637815465)) (lf 16174948553) (lf 16175145137) (lf 136353669906516))) (node (node (node (lf 11476885643) (lf 6051171644292049518604) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 990893084902883376) (lf 1466419) (lf 1466419)) (lf 66526963769431) (lf 1720444884563640382)) (node (node (lf 116560313385109) (lf 990900779068473356) (lf 116560313385109) (lf 116560313385109)) (lf 12685107381) (lf 53332690018337) (lf 3195205)) (node (node (lf 11476983971) (lf 6936768486617095995412) (lf 11476983971) (lf 11476983971)) (lf 14027399367) (lf 16712016073) (lf 98967589650476)) (node (node (lf 6862972516324592599178) (lf 8560136011600552755226) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14430134467) (lf 2007219) (lf 139654620758136))) (node (node (node (lf 11745222795) (lf 7969660049559096819724) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447573) (lf 990895284463042616) (lf 103916265447573) (lf 103916265447573)) (lf 136903762026697) (lf 3514795)) (node (node (lf 2214797333) (lf 990876589946519566) (lf 2214797333) (lf 2214797333)) (lf 1564861) (lf 123709890896033) (lf 3211609)) (node (node (lf 11611218085) (lf 990906277163565076) (lf 11611218085) (lf 11611218085)) (lf 14698504331) (lf 2056363) (lf 126455514972206)) (node (node (lf 130304007577741) (lf 7674638256163890004000) (lf 130304007577741) (lf 130304007577741)) (lf 134705007239381) (lf 16712114389) (lf 9150395804158429397038)))) (node (node (node (node (lf 1597587) (lf 136353804124246) (lf 1597587) (lf 1597587)) (node (lf 105015105904807) (lf 7674737335355692335136) (lf 105015105904807) (lf 105015105904807)) (lf 52232641372183) (lf 13872496543863466164280)) (node (node (lf 11879587985) (lf 6789122472035066576908) (lf 11879587985) (lf 11879587985)) (node (lf 16711622825) (lf 990910678028714046) (lf 16711622825) (lf 16711622825)) (lf 122610245066907) (lf 3326231)) (node (node (lf 120409073868939) (lf 5903633724897170210836) (lf 120409073868939) (lf 120409073868939)) (lf 1459212463588810818) (lf 108203214782563847118798918) (lf 3228009)) (node (node (lf 3825541157) (lf 999920073622405142) (lf 3825541157) (lf 3825541157)) (lf 999913480043151502) (lf 1974385) (lf 116560715481146))) (node (node (node (lf 1006739467) (lf 1130506870898262042) (lf 1006739467) (lf 1006739467)) (node (lf 132503030849709) (lf 6936768496512700645414) (lf 132503030849709) (lf 132503030849709)) (lf 135804653068487) (lf 16711884985)) (node (node (lf 14161240211) (lf 990888684440387596) (lf 14161240211) (lf 14161240211)) (lf 9224218816401005428890) (lf 1576312652513886294) (lf 3326257)) (node (node (lf 1279055281669750796) (lf 6493974571253223391252) (lf 1279055281669750796) (lf 1279055281669750796)) (lf 1646665) (lf 62129454243913) (lf 3375485)) (node (node (lf 3154485291) (lf 6789194537325686030362) (lf 3154485291) (lf 3154485291)) (lf 132506252353737) (lf 958547) (lf 131955757547606))) (node (node (node (lf 3020038157) (lf 7010402336126691033100) (lf 3020038157) (lf 3020038157)) (node (lf 12148170899) (lf 7674692308155511570480) (lf 12148170899) (lf 12148170899)) (lf 103972048106303450790821912) (lf 17114783935)) (node (node (lf 1252047977019793426) (lf 1044956069225103372) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 103916332548268) (lf 1585320401457315872) (lf 3162439)) (node (node (lf 1351717) (lf 7969822183543728963604) (lf 1351717) (lf 1351717)) (lf 14564270277) (lf 909387) (lf 117659287601196)) (node (node (lf 11068316686594672508964) (lf 990906277566218266) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 8043744303020015894674) (lf 2056403) (lf 7822203208151649861676))) (node (node (node (lf 2214731791) (lf 5903633720499123699724) (lf 2214731791) (lf 2214731791)) (node (lf 103915996881045) (lf 990910677626060856) (lf 103915996881045) (lf 103915996881045)) (lf 8265118743802991411352) (lf 3260681)) (node (node (lf 5972959257) (lf 7674566188674247294990) (lf 5972959257) (lf 5972959257)) (lf 1564833) (lf 15101206689) (lf 3342681)) (node (node (lf 1324083581899038754) (lf 6936669408524805292054) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 182523896823820) (lf 16175177901) (lf 102266661453876)) (node (node (lf 130304812884109) (lf 8560081971703559094304) (lf 130304812884109) (lf 130304812884109)) (lf 134704738771093) (lf 16443416757) (lf 136351119769646)))) (node (node (node (node (lf 598033) (lf 126458870415456) (lf 598033) (lf 598033)) (node (lf 8781442908838841073806) (lf 990910676015448096) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 103367511405016791359471638) (lf 16712130745)) (node (node (lf 1204243) (lf 7674566187574735667212) (lf 1204243) (lf 1204243)) (node (lf 11584834534455804051482) (lf 990900782826569796) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 9224362949183415074970) (lf 3277089)) (node (node (lf 119859250946186) (lf 5903651739295679725588) (lf 119859250946186) (lf 119859250946186)) (lf 1630279) (lf 131407277777095) (lf 3408241)) (node (node (lf 7046897705) (lf 6936696432321592819738) (lf 7046897705) (lf 7046897705)) (lf 1071978770662473870) (lf 1657386792661942320) (lf 126456320278586))) (node (node (node (lf 1812062219) (lf 846773493613166640) (lf 1812062219) (lf 1812062219)) (node (lf 11879686313) (lf 7969822193439333613606) (lf 11879686313) (lf 11879686313)) (lf 8191327264458147414166) (lf 2056411)) (node (node (lf 5704687637) (lf 8191183108030599725068) (lf 5704687637) (lf 5704687637)) (lf 4094124085) (lf 17114603743) (lf 3277113)) (node (node (lf 1297089471455625232) (lf 7305631310497920057364) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 7047028807) (lf 13282196226605859799080) (lf 3473789)) (node (node (lf 11611234467) (lf 990888685379911706) (lf 11611234467) (lf 11611234467)) (lf 5839167571) (lf 974899) (lf 131956025983066))) (node (node (node (lf 94567664820362) (lf 5682263784414951669772) (lf 94567664820362) (lf 94567664820362)) (node (lf 33538930286613) (lf 8560136023695180660784) (lf 33538930286613) (lf 33538930286613)) (lf 136903762043093) (lf 2089209)) (node (node (lf 117657945956498) (lf 6936642382528994508814) (lf 117657945956498) (lf 117657945956498)) (lf 174830805049402) (lf 123710025212065) (lf 3457357)) (node (node (lf 1315079681179164706) (lf 7674692292762348781588) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 15638143177) (lf 1630363544824922154) (lf 136350985551916)) (node (node (lf 97318390292645) (lf 990882088712699936) (lf 97318390292645) (lf 97318390292645)) (lf 12544308436063486623764) (lf 2007157) (lf 8855247897879028072492))) (node (node (node (lf 3288473613) (lf 6125012663782550487052) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 7674728343549600366652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9150593986187708924056) (lf 3244303)) (node (node (lf 12416393367) (lf 6789194530728616263694) (lf 12416393367) (lf 12416393367)) (lf 1515697) (lf 15906709701) (lf 3162463)) (node (node (lf 127005338427555) (lf 6936696430122569564182) (lf 127005338427555) (lf 127005338427555)) (lf 14027415695) (lf 7584210991) (lf 126455917625396)) (node (node (lf 8707709976289488486540) (lf 8191183119025716002848) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 134704470204565) (lf 8121147479) (lf 9150539919346505515054))))) (node (node (node (node (node (lf 286739) (lf 8264979113515059462196) (lf 286739) (lf 286739)) (node (lf 34637904994343) (lf 990895282852429856) (lf 34637904994343) (lf 34637904994343)) (lf 9003002017000365523092) (lf 17114783975)) (node (node (lf 9731956877) (lf 7305604284502109274124) (lf 9731956877) (lf 9731956877)) (node (lf 1405154423310975000) (lf 8191291220809935880252) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 1558295504352788506) (lf 3277077)) (node (node (lf 12416458905) (lf 990895281644470286) (lf 12416458905) (lf 12416458905)) (lf 5570601027) (lf 15906414757) (lf 3490145)) (node (node (lf 126455515504802) (lf 7969822184643240591382) (lf 126455515504802) (lf 126455515504802)) (lf 14966988943) (lf 16175194287) (lf 1753174))) (node (node (node (lf 1384593) (lf 9372026955618059157562) (lf 1384593) (lf 1384593)) (node (lf 62125695688749) (lf 8560081973902582349860) (lf 62125695688749) (lf 62125695688749)) (lf 135804653084887) (lf 16712114393)) (node (node (lf 10403094675) (lf 6936723446222775697420) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 990910679236673616) (lf 103916399648923) (lf 103916399648923)) (lf 14832845012) (lf 3408169)) (node (node (lf 1812111373) (lf 7010456383720266088468) (lf 1812111373) (lf 1812111373)) (lf 13490512067) (lf 1108016365787996358) (lf 3506547)) (node (node (lf 15637749927) (lf 990879889286758426) (lf 15637749927) (lf 15637749927)) (lf 62128917192721) (lf 16175177937) (lf 123159530176596))) (node (node (node (lf 10403045515) (lf 138003474792510) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 990910676418101286) (lf 16174686377) (lf 16174686377)) (lf 1777753) (lf 3113020)) (node (node (lf 98966248267922) (lf 8191201122429109239820) (lf 98966248267922) (lf 98966248267922)) (lf 4094074925) (lf 1144037465621479638) (lf 3309887)) (node (node (lf 11208532131) (lf 8560009907512451268628) (lf 11208532131) (lf 11208532131)) (lf 7047094345) (lf 16712081641) (lf 3441023)) (node (node (lf 11745452171) (lf 7674692296060883664922) (lf 11745452171) (lf 11745452171)) (lf 14295916739) (lf 2023669) (lf 139653412798566))) (node (node (node (lf 148437156888591) (lf 6936642381429482881036) (lf 148437156888591) (lf 148437156888591)) (node (lf 103915996995749) (lf 990906279042613296) (lf 103915996995749) (lf 103915996995749)) (lf 136903762043033) (lf 1974497)) (node (node (lf 2214797335) (lf 6125012664882062114830) (lf 2214797335) (lf 2214797335)) (lf 17114325167) (lf 15101305049) (lf 3490133)) (node (node (lf 11611185315) (lf 990896381558767636) (lf 11611185315) (lf 11611185315)) (lf 1794251) (lf 1958091) (lf 116559910174766)) (node (node (lf 97318390243469) (lf 6789194540624220913696) (lf 97318390243469) (lf 97318390243469)) (lf 121510330785941) (lf 958517) (lf 6862999539014284247086)))) (node (node (node (node (lf 1335435) (lf 136351925076026) (lf 1335435) (lf 1335435)) (node (lf 91277957880799342247591950) (lf 7305793446681575456800) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 52232775720983) (lf 2039929)) (node (node (lf 10805715085) (lf 8559982881516640485388) (lf 10805715085) (lf 10805715085)) (node (lf 12416622761) (lf 1044956072446328892) (lf 12416622761) (lf 12416622761)) (lf 121510733439131) (lf 3227927)) (node (node (lf 1269787) (lf 8560181040999756775438) (lf 1269787) (lf 1269787)) (lf 14161600707) (lf 134156257886372) (lf 3457383)) (node (node (lf 3825541159) (lf 990899680227917846) (lf 3825541159) (lf 3825541159)) (lf 14966907023) (lf 2089199) (lf 1966192))) (node (node (node (lf 1646761) (lf 138003474399246) (lf 1646761) (lf 1646761)) (node (lf 11216124826914795094032) (lf 990910676283883556) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 135804250415255) (lf 136905641107641)) (node (node (lf 12013723795) (lf 6936768482219049484300) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 999920078051590232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 69825498701915) (lf 3244337)) (node (node (lf 4093911061) (lf 990876590349172756) (lf 4093911061) (lf 4093911061)) (lf 127008023044291) (lf 1108016365720617126) (lf 3449251)) (node (node (lf 15637881001) (lf 7010510430214329516058) (lf 15637881001) (lf 15637881001)) (lf 16175079633) (lf 16174948529) (lf 139652204838996))) (node (node (node (lf 13624369291) (lf 6124958620587021942796) (lf 13624369291) (lf 13624369291)) (node (lf 3959857203) (lf 8560118009296671146032) (lf 3959857203) (lf 3959857203)) (lf 66526963769429) (lf 1720444884563509310)) (node (node (lf 1237015) (lf 990906276626694156) (lf 1237015) (lf 1237015)) (lf 12685107373) (lf 53332689952801) (lf 3260741)) (node (node (lf 12013854883) (lf 990888684977258516) (lf 12013854883) (lf 12013854883)) (lf 14564270279) (lf 16712016041) (lf 1409068)) (node (node (lf 1417261) (lf 7969849208440028119066) (lf 1417261) (lf 1417261)) (lf 14430134419) (lf 2056439) (lf 6641611587432091074604))) (node (node (node (lf 95667176464522) (lf 990873291277369356) (lf 95667176464522) (lf 95667176464522)) (node (lf 101716973625493) (lf 990896383974686776) (lf 101716973625493) (lf 101716973625493)) (lf 136904298930377) (lf 3383707)) (node (node (lf 3825410069) (lf 6125039686479826386958) (lf 3825410069) (lf 3825410069)) (lf 12819308721) (lf 15101304993) (lf 3227993)) (node (node (lf 12148121765) (lf 990910675210141716) (lf 12148121765) (lf 12148121765)) (lf 5436383245) (lf 1663147) (lf 131953073193006)) (node (node (lf 103915460010125) (lf 7969786161343779700768) (lf 103915460010125) (lf 103915460010125)) (lf 121510599237781) (lf 16712114357) (lf 117659421818926)))) (node (node (node (node (lf 1597603) (lf 123159932829786) (lf 1597603) (lf 1597603)) (node (lf 96218744414351) (lf 990900780410650656) (lf 96218744414351) (lf 96218744414351)) (lf 65426780905495) (lf 13872496543863466033208)) (node (node (lf 14027071633) (lf 6936696424625011425292) (lf 14027071633) (lf 14027071633)) (node (lf 1116994424494424216) (lf 1044956072580546622) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 122610245001371) (lf 3490077)) (node (node (lf 102264984453258) (lf 6789077440436839301140) (lf 102264984453258) (lf 102264984453258)) (lf 14295802051) (lf 108203214782563847118798886) (lf 3309929)) (node (node (lf 7046766629) (lf 6125039693076896153626) (lf 7046766629) (lf 7046766629)) (lf 1071971074081079438) (lf 62129454063665) (lf 117660227125306))) (node (node (node (lf 1812045835) (lf 138003474497562) (lf 1812045835) (lf 1812045835)) (node (lf 11879702697) (lf 990888686185218086) (lf 11879702697) (lf 11879702697)) (lf 122609976533143) (lf 136904835801273)) (node (node (lf 7748434236364146507923) (lf 8191147079233580695564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9224227823600260169882) (lf 123710025195735) (lf 3178809)) (node (node (lf 1279055281267048460) (lf 6789122476433113088020) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 4899528773) (lf 66528037642313) (lf 3391869)) (node (node (lf 3959791659) (lf 6936768489915630878746) (lf 3959791659) (lf 3959791659)) (lf 132506252353681) (lf 958515) (lf 136353804124246))) (node (node (node (lf 368653) (lf 7305550241306580729868) (lf 368653) (lf 368653)) (node (lf 12550824099) (lf 7969840213335401267248) (lf 12550824099) (lf 12550824099)) (lf 103972048137830297584074776) (lf 17114718431)) (node (node (lf 152837887819799) (lf 5903624714399380570126) (lf 152837887819799) (lf 152837887819799)) (lf 1564735) (lf 1585320401457250336) (lf 3211591)) (node (node (lf 29140078338083) (lf 990893083023835156) (lf 29140078338083) (lf 29140078338083)) (lf 15638012101) (lf 909355) (lf 119858310889516)) (node (node (lf 11068316686594672508940) (lf 990910675612794906) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 1744981) (lf 2056371) (lf 9150368781461153497132))) (node (node (node (lf 3288473615) (lf 6936651388628737638412) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 999920075904106552) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9150593986187843240088) (lf 3293449)) (node (node (lf 5973155865) (lf 990879888481452046) (lf 5973155865) (lf 5973155865)) (lf 1548473) (lf 8302034753247350751392) (lf 3359067)) (node (node (lf 1324114368224616482) (lf 990876590483390486) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 182524299477004) (lf 1941677) (lf 117659824472116)) (node (node (lf 6936768500368374268044) (lf 6936804522011184791584) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 134705007206597) (lf 2023543) (lf 7822257252446690033710)))) (node (node (node (node (lf 335897) (lf 139653010145376) (lf 335897) (lf 335897)) (node (lf 8781505959783715651726) (lf 999920074293493792) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 122610110882003) (lf 136905775456473)) (node (node (lf 1543675923) (lf 7969714092754625363980) (lf 1543675923) (lf 1543675923)) (node (lf 11584834534455803985946) (lf 7969930296323065118788) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 9224371956382669815962) (lf 3195173)) (node (node (lf 981886983751221386) (lf 6125012668180596998164) (lf 981886983751221386) (lf 981886983751221386)) (lf 1468220762355195970) (lf 135805324288199) (lf 3457393)) (node (node (lf 89464347826477860678582308) (lf 7010483408616565243930) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1712209) (lf 16175194345) (lf 131953878499386))) (node (node (node (lf 9597722763) (lf 1130506872374657072) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833321) (lf 8560118003799113007142) (lf 132503030833321) (lf 132503030833321)) (lf 9076798002144061571222) (lf 2056379)) (node (node (lf 10182981059645284720658) (lf 7010609501709550452748) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 4094124077) (lf 14967070935) (lf 3309881)) (node (node (lf 15100813457) (lf 7674566191972782178324) (lf 15100813457) (lf 15100813457)) (lf 5436416069) (lf 16175145191) (lf 3506557)) (node (node (lf 12550774955) (lf 6936804518712649908250) (lf 12550774955) (lf 12550774955)) (lf 6107603027) (lf 811091) (lf 139652607492186))) (node (node (node (lf 11543879818) (lf 5903624713299868942348) (lf 11543879818) (lf 11543879818)) (node (lf 31339638464533) (lf 990896383437815856) (lf 31339638464533) (lf 31339638464533)) (lf 119311441764505) (lf 2089201)) (node (node (lf 14362542231) (lf 7010429358823966933006) (lf 14362542231) (lf 14362542231)) (lf 1432213954964701230) (lf 123710025179345) (lf 3244369)) (node (node (lf 1315079681447624741) (lf 7969840197942238478356) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1663051) (lf 1958125) (lf 139649520484396)) (node (node (lf 103915460059301) (lf 6494001599448057430048) (lf 103915460059301) (lf 103915460059301)) (lf 121510599237843) (lf 991349) (lf 139649520484396))) (node (node (node (lf 5435957261) (lf 6493947545257412608012) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 7969876248729490063420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1794139) (lf 3260687)) (node (node (lf 14563877015) (lf 6936768483318561112078) (lf 14563877015) (lf 14563877015)) (lf 1515681) (lf 15906709669) (lf 3244383)) (node (node (lf 95668787273890) (lf 7305631311597431685142) (lf 95668787273890) (lf 95668787273890)) (lf 14966988999) (lf 8523735143) (lf 131953475846196)) (node (node (lf 8707709974640019669132) (lf 8560118000500578123808) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9003002018649834406084) (lf 8523800679) (lf 9150548926545760272430))))))
set_option maxRecDepth 524288 in
private def p20525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12025c9cb75072d2e46023806e971f19ac3954b8d81fa036a5c5c1af0aa12e2610f82210386060a5c3c6b30ced2e160e282ae96fb2df42424b8395fe031a5c0c6770d6608ba5bfc16f04f12df6584864296f719ac2044b7981aa2dde345867096db17c42844239847208dc0184b57878a12625a4c1b916911d0e560874296930b0c3218b4f053d2ace04b81409107109423d474387821cce1b08480847b090411e80308e6302b406d472f8bc2113c309472d8cee1acc1184729889a184a0d6c1ad0aa10e562b383948e4f0c2419947238896184a390c63d16ad1c7e0e28b488e3718f45594717825e220a38ac4f916d9145627c85148a2f13e428b46798e8619e2385c7430e151b3e38d86ce8d431c6c35046b18e361ac233fc71b0cfd1b6638d86d88e131ca438a46a58e521a92347c7290d1d1b9e38486e68d2f1c2434b455d8e421572380c7210e3d1b96397872c8da71cbc37246c98d921b4a37ac6c90de91b8e36486e28db71b2436d46fd8e021c5a363c7010d8d1ace38086b28d9b1ccc36646c58e621bf2353c7310d891a8e39886a28b8b1c9c2e246798e4617120cfc6a7033d008e33c80228cef19dc01146718ce2008a5adc1bb16b52c0e0d08b02960318f45804afd8c7e2bf202ec09300b92b860818ae08cb718ec32d449b8c7a126a15bc63f056d127e31e849e893318f424c449d8c7a1272157c63f055d0ac631f82b0856718fc15942b58c7e0ad25bac06f0092012c2b84973891a046a43ac875122a049c4b94b73879a0f3c00c499787861012238c8cb12ce04b4506446f88de11c2472c121025a223246bc8e51096049c46b46a98e421aa2499c999126a049c4494891932e22440938932960f190c360cb070d812dc6259864a912f220c44b81271339220e090812d11052dbe21085da8cf71cc433d806296db15fc28a46e1875204f4370871b0d3919ce394867300451b7e1d486df00451a2e398868a88e311c40184b6396c61a3a342c7330d091a0635987010d012dae04f80d296d308bc1458b678d761aba1dbc3b700611c9639787250b892d96398867a8ddf1bbc5b1c7290d352d8604b80308503008c14086f08dbf19cc39486de823b0234018411b823a003408d4b5f8492091c0184b5d836e0b0414f4b5b846a2d662c3821e8813179432044018802172c2044b57893a15c41e983d1038206f400c46e98e5e1ba25aac23304352d4e119821e8e1f1c8438747418662149a360c7410d822d4632685bd05352d3e56c8734969b0f042568480969318fc17485910ae2125c1b6836b16920ada5a5c5ff0afe192a5a4c2570e8d2c6e1b385708b6b16d458d4b478b2615c25a2c35700612ade31f8ab5056a2adc12b825916412d0e1408022956b18fc2b781c903962ad235dc7290d751afe38086be88370f0420d4b3788b22cda337c57b0cdd1c662bd864a8abb1c642ae4b418aea2cfe1b38b2e963b18fc2ec825704b22c7424f480b87a2006239bc5e5101519ae3358736962b0d8458a4b3d8c7e071417182b2967707142b84b398c7e071417485910cb6174c15b466f8b6a19bc58d4b37878610fa55fc5cd0bb2100a37bc63f038a0ba42c882af0ba6196a337c6f70c9619bc2d98abe966b1d0c37b4b1b890a120c2aa8b1a95af18fc08a836d15ae2cce31f81cb022a0ad2383c029005a050237cc58503e516d63a087450cde19ac39a86f90b6919b633687068b6b120c2da8640966302b40704477850608941814473964a192a221c473005a11da1e3c3c70792006221ec4430ba210f2597c5850ae12cb61b4836500312cae3208b0d165317fc2bf864c8a3313e428c4b278b160cc4305852e964b2c343234b23834e068428546fb8cda1bea39cc7390df12c861b68b1c963f013c0898b1d86d600623a3c25900311c363868746963716ec3254b198e7a1b7639086dc962f166c38ec7370e721c7258ac7450cd61be43a0866f0e6a19042da8480962715ec3264b11838a087a587c57703e52c3658387408e1b1cbc3864b0b81fe036a584c6f7160f1d0c39a46ab8e421aaa582c17f0b1a060a581c17f0b1a2b7a33ac28b00461af4140c71b0ce909de13b85cd05012c061e5849a95ff02ac05485da95fb09441574afb8bda17bc0664af98ba6176421d441f883e109c2ed49ff93fe279c0ce89f493ff06640cd89fe95ef040c0184a158be609ea507ca0f06720cdc5084a0f942a0cfc5074af5829a07320f9c63f037e15c202ec1f300b92bce05380c695e306641434aef822e04641568aed892e15c2575c0a7086b040c06340178306005c1994431886a10c42ed4ae98b560ee2573c35100612b961e2811895c718ec30385da95c3029c13780c68d3f1ccc34f4adf8342051c0c14005800a008c18f86710dab1cc436a4acb878a128431e84b915952b76012847495b7164c1ce4ad98e861b0256bc5d9093d2ace559849e95ab18fc0df82cf05652b4e128827e95a31a3c394867c957b18f455e4acf852609ea381cab90e052b3631e83cb097e2b2e1b38498959318f41e584bf06ce127a563cac70cde1cd432285b30b6e193c14e86c38e8a1ce43614ac78d821d0414e85bd0c9d2b1602b81d895870d5c2a842ef83f20bbc13c4ac18dee19bc55fc7350c812af61b383cb093d2aee12b818295731d0c3a04ab7893a176415a4ab5893a2ace1e883d30031) (ReplayFast.packedGroup 6 0x84c2b84d058052016a681c02b005a148c2a84d01831e0a1a377c6ef08a533fe07f842901b933f633b86bf050d33ee0ca8286988f04146234add80522b7267cc0810d3533de1a08b4299eb0d4c1fc831a90bb09cc1fd8cd68e2f1c5c42e812510cd310603a8c4099e7039404fc09f01a1001e003815a807f021c01f806e98db31b43384cf19686184435e828c99df04141f7847c99db023c675c101028133a607c80a50191339e085834f08f9339605380ca999303e46644ce396ca0192670c68b01a1337e006805a99bb039c0694cdb81021cb266cc4ad0782120a66bc1030199335604983b88d3719cc34d4b87970e08b2669c3ef186133462bd85f90c992fbe2f98bee85030a042294ccf8abe158c10f4ccd86760c141ec832308aa1b643784ccb8aee1422664c0a5018d331e1b383988d371a6c09e4cc5814a03e406e4cc3828e05c2660c25703920aba65fc52f1732149a65ec50f035614225f5c11517d518a60828af28c3b0c0c30e86290bb532ee2d78302997302245c8480b8ade07244058498963b176458e4cb78ade07240e5871a982f182c1e18c168aab18041e08554996b2e943254cb38bb2122424a8ab5056d32c65848486995f17f42268cad8c822e3c309443b8a2a184c18e8447087532ae1988741193e11142978b0b034e32a6009817e994f0c741cf83928e171c2c39a4ca58e7a1c042cc4ca3804a036a58ec49f06da2c72650c3cb0875327e198860b08752dc63008b70993b125455b4c9b873e14c42cc4c9980820aca64bc25515fe09fa3fcc60b0a4d1fde2a086388fdb15ec1d185988fd314c4112859a8faf07e40ff824100b51f562e982788fa709445698279020603223a5c505080917760b7857703f10bbe3a58c950c8e190415c82cb0bba177c3e987d70ff209440df857705dd1f4e2ef85e70fd91d2e20486410c8e17742f3874b0fd210243ea8c9504a21fda3a5c6410c8e0ae42f385dd192a0b2c3a587e70fa60a4c0b7857704ee143c13c80c501860c5c18c8253003208f40e081f88e971d8415c8251052609e4165816f0e953256161864696ff174431c47d585720b2c3ea829316fd324e2f382bd0c852fbe2bb8bee986b0ee4046839c8c3f18ac30f85da81b3004c00680d91869324605880af0bb5323e01f808700b532362c6821a9917004c5e24c89822e2fa40374c8787b2027c05f4c8584ae072415a4c838aee142a640c07f0ce131fe28f842b066531f62f9850e98f71b6c34a439b804a016a1cac395073531e62c4865a98ef154463ac02b08f5026604c83b898e7009423d4c7181a2001c0ba4c6f821211ea636c68b16d531ae0568b0a98d30cf43394c67851e0c0a632c0f1013e318e20880d498c311ec23a85ed0c06176a1f0c3e107e2176a278c4f10771317e12a829698bb13c423d4c5b8166176a62cc26b018d315e2818afe98ab06840bf4c5389e211f2628c0a70191313e31b8296989b010402d4c4b809a0462624c03500c9311e1f780c896a32ae456c8b508d87193414dc6c305353116049805a962f2c5c3204c43965a30aa620c0e71876028433e868f01a500265a180230d221b6c06a8009063d2ede1e5843e951712cc5db4a8395162a0c2678a04987f17d41e38404987b01dc03a89ec987700f40314c39810601e44784179831a05e237ec6fd0a7930de4f88a6994d213445334c3596e610fa386c5ff16521c3438a472786961c9a619c14302b51c0e0888b488ca3194438184d6986304140664c2f80520502616c183043930ae2c585709853010408c4c27808e0462612c08700c1308e2ef86449843071415b437586c20dd260fc5f90c9d0f5605a83d50022046260ec0ad01b91d263a4873f0c9e16cc3204c1b82aa0c4c2874c198bf2300260bc5f50bb504de05e8136982b009406447418b16182c3a04c13859e2eea608c5e50c89303e0dd81fc981b06ec10f4c0b8be6176a604c16f04fd301e15385da980b2cb42b84c038be62dfa600c641161a193a5ffc60b0bb52ff62f9850897f717ac5d044818ab212025fcc58f0cb52f0e2c88bc2900316044004be985c62fa2177c16f05de0aba5fbc44b07b52fd62b48bae97e72b042da4bf181f2036a5f7c16f0a152fb612882b097d7072c1594be9838a2eba5f3c2c90bce19125f2c6790e6916fe2df855c97c719cc33e4be18bbe1902567c5ef159d2f7e2b781fc97bb03fc06f480985920b0c4044bdb834a06125ecc027005605023eec2c905961f725ebc1070282009c14b4bd5855a15c22a9c5530c952f4e2f8840297a30f0c2014bc9878a2f225e7c02507712f36128827a9797164c17c821a97930d9c24c4bc783e215c25e2c0fb01b52f0e173865a978305bc5dfc5770a1d2ef6012847c977706fc1574bb984a2176a5dbc5f90bbe15525dac1bf175d2dee0e481cb078d05960b281f8877f0efc5bd4ba18c062e825d9c5e508922ec426a4baf859a2bf25d6c2e31709155656084810aaa2eb25bdc5e516f62b042408745175d2ec65d48704975f15543254ba18a822e825d6c64b17571d145d4c66b0c812e86293852d0abe16345918ba102fd2e9e1e283fe974b2c343214ba38b1a149a373c6e70e7d2e860a3850a973f1624303834f06ba149a5cec3c307fd2e6e0c98b8080d3071c034821e9733069c0bf4461805a2af41948461172f1cc421e4b958e72)) (q (ReplayFast.packedGroup 6 0x1364221860f0ce90c8e0388031021227a4041807514aa0e1c47f4263860a02741314285860a0274205826381aa1a4436c831e81630d7400d809d021618dc01880b100e2102c5bc413f827e02be2828a508043039400d800d06b62954640801f9a0a22ba00dc021015e261400d8a4b033a297400f835106ba0d5c5298a5714a2098c09f894c84c7006c525819d14ba0654511818f146a0624009883f04c5007e00d8a4b033a29740ca8a23031e28d40c48013107e007c131cc4f18ad007e00d8a4b031e28d40c48013003e060a109cad101a104fe1ec830518c9007e00d8a4b032a288c0ce8a5d0a0a29444a6818f146a02bc4c2801f0a22148c529813f14ae2e842088285199904fe00d8a4b032a288c0ce8a5d027e1414528818f146a148c52983050a8214842888503129a20fc1098479021227a413185db016a3472131c0b31a39084e05789850042007c04e840b06461b6c34a80d2827f004c00683c7129a006c525819d14ba0654511818f146a06242818505080a060c60e801b14960654511819d14ba14145288013001a0f1c1eb818f146a008441f85110a4614842a08a530bb60c140598315136e1b2c36a83230242102c63789e88037006c52e81971446004c0c4821302e215dc0c88a3502fe06ec0fe813f001a2c142f8861d06320e6c018808705e23032109c1890026006c52e8191146a060c0cb8a23001a04fc1e383d7003e027441f825b04aa030c1318c17129a149405f8a530d06084c52b810b183a3184014835914aa34a469e4213815e261400f8d388037004c006813f078e062400a883f0426253400d8a5306a2355c51a818b1446180c2fa826318fe1d2a301c62d0a061d2a109c1030186354c57d82968037004c006813f078e02bc4c281890172084c12d862d14ae104400d85f10809006e0c48013001a04fc1e383d70042007c00d883f0c0617b431085db016626dc09086cf84f627a2301c3570c5a295c14b8025020e27a437784d109922ba452a4213817204fc1eb80af130a007c0c4809d017e1a0c1098a510c0634e452b4603821618dc280862d18be141413f4213813a007c09f83d7017e1a1c3678021060a0c5209fc0af130a007c00d8189013a1bac529821304b609543018c87129a339c13f850514a22e8452b810b0c6e02c41ae840b08fa00c4264813f16c5339e2f98212990f180c10982550312004c41f80ab04e634642ed8a35189f14840c14ba18822007c64386830daa352a414cc8f1819180e00986eb19ce062452e8191146a060c30586030a22084c12a80af0ba2065c511826f016e25342e38a53130a2e8452885090ae620a452b810b08f20d640148d3b14a920a600f8411199a0f6429c8828974329740cb8a23042605bc137894d001a2e840148059115e04b46a04ba1802a0c6a109c6eb0312004c00a8213189e29740cb8191144628d430e818317420a5c6acc02d0635313e10986eb14a602bc4c280210312004c41f862d14ae313c0c18a350316288c2828a51060a354c4a683d918cb0c54365868b18c9354e0818aff0c420a5a627c0af130a294c0c4862d14ae1044010801f013a144419286db0d2a318a316c10b189d084e3758a53015e261401081890026171c673862d052e042c0818a57129a10442818a23031628d40c185110a02294418283d90646084c18a4ce7831229740c88a3503062c1429346eb99ce17ac673818900261bac52e8191146a060c3018197144620fc57f8d531a6a18726a9cce704aa2b3a375cce70c1e0624009883f0c420d4431686371aae2bfc52b8a35129a062c511850514a20f642a08a57015e008400f801b001a004c00a883f0666102c5b9843f08aa176c1c786eb016623fc5b28d529aaf148c0c14d53987626da673cd4119ce354c52b46ef8dde04f26a9c01f0036355409e86990d16354a6aac4d1099a29541bf8a5a9aa702bc4c2801f1aa302740684d4f82fe28d26a6c48d0945339e0578985003e006c0c4809d02160d3c673803108f2132409f840b16c727a466e8b630279352e0108305063d35261a883328163042c1ae80b11a8f307423d4d3b86de3134457461d999605c213dc1271a8622ba058c10b0c6e0d7423c40af815e02c40c48d3b149603f413d829705fe18726a2c35316c1187641f82f10c39350e047805a9a770624009883f031e06540ce8a35144629740c185211a7509ee41f827b0be6324213dc0a5129a02b44db80af0b8e09ec0908d4185fe27a269fc36f1a7b016c4574d3b8a06324269cc68b013a318a69bc3d707b20c6c5284d3586120d2c18d4d338c2234ba698c609098a2fe2697c2ff149534b619c831e9a570f1424e4d2986de29641f58a509a4f03a40ce8d2581a20a2c691c6bf0d2534861c188fe9a3f00d403980629a37323c47f4c1d9a3613cc4f4845908d6132452c83ef09ca253452a8083013e261460e8d1d824226da04fc9e9027a1a64345809e9a3713cc4f4845908d603b4073894d130a029406e4d19831e062c525826f1445311e0538c4684e32bfc064426384e2098c2ed4d17804a00a423d83c308f934566488cfe9a27031c57d8afe9a230fac18d4d0f8c0a180c1994d0d86b613ac574446f876211ba685c58b0a51342602180450ae1341e2148d06998706846614d0781fe307236bc08f006113c61ac84f084271b3436b42118422) (ReplayFast.packedGroup 6 0x137c56e83ef14b10c9600f89e9000a029c4db807114aa0d2c52b8105064a0c7c47f80a5130a02ac0548015107e3104205815d066611bc630434b803e27a418f88ff00ea01c452a8005014a261407380a7136e006c00a8a5919ea29441a08452864b007c4f4831f11fe01d40388a55000a02944c280e7003602741a6835906a6294c52b8a5118c633dc348431f863e323c457431f800a007c4f480a7060b048c4db4263820a0d64018413b99ea2962038c015000a02a40558037003e27a404180a5130a039c00d8671013a00140528985003e27a40738ce0806f0cd41a3833914ba294c41f833f068a29440388a56803f001405580a9002a20fc080801f14aa04ec01886d7115e00dc1a3833f068a0ce452e8a5114ae294c038c50118fe176a01bc0a7136e02944c2808911fe00dc03880ab0152006c41f80630cfa296433980e901d6292c52b885d07de13a467785db0c0a2b720f0c6230c5e2bfa09dc13b14ae00a4002810109e6050209dc3350052007c52a8005020202944c2813b081e296c0a084dd14b104ee052898501d602ee00d809d01a61a4402e8b42803f0014080809714b213b40a0400b936e002c4a64005800a25341318005015a26dc4a6800d024e007a005c12113d100164c2800b14ba001452b834903c2253400d80130176294c208813b13d20c14528831f00e2023c0448c690ce222bc47f867d0daa312419282030a26353a182c00514ae10440058a5d069207844a683d9060a0c5436686ed1a66115218fc00b14ba001452b834903c2253400d8015063e29546a28353020e292c3088a5909da34dc1dc84550b2a1bf4379431f801629740028a5703c2003418f8d3d001629740028a57020e292c308802d069207844a6801b002a01fc5a186f11a6e115218fc3490036003402d88af00fe2d0c3788141099234cc22b413b94ba295c1a4800d025a007c09d40bb801a02ec014834d06960a1452a405d80fe017209dc01b001a0054090812d063e26dc4578a55027634dc26882808177261405d800b14ba001452b834903c2006c00686910d2a2d0c37a80710062080452d840f070229541c188ff00e634f21c0c3490106132c4f48457020e1844525420186fe0e3c52a807911fd02ee1008984800b07840058a5d129a006c04e800513d202ec529834f07022954041834704c604fc4c2445397c630ea1c0c00513d20c8e006831f129902ee006894d000a27a405d8a55063f04b462288ae84f7189c30d8c90817709ec0168025063e294400a80ba863f003469f427b801a09ec0188355050b34fc528427b8052253413d8263130909ee0f0800513d2002c52e833d0106006c338868b040307846a8400583c2002c52e801b0212080452a8347000a296c2718285021230ba002c32314a609ec4c2800b14ba080452a83470212078400d8415000a0d545288305063e1b543388c8100bb01e402e4005882a006c36b8031115e01c40448c81000a19ec47f4323801629741008a55068e04240f0801b069e0a1636b8031115e01c40448c8111fe2d9401a806284f7253405689b704f6049c457427b8212023c52c84e9028108061ac828483c325340778a4b01da35020aecd4708f1056e52880bb86360fac52c40af84be057204fc3570635008e34486bf05190086274810908f9002e4a6883f00160f5c0118323115e049c4db8a59015a02d405989850042027c52b84e90212187c23e409f8042005469b402381760f5c00d809d001a005441f89e9024204b44db88af14b202b405a80b3027626140108d3714ae187c6888a51188a295419f8b430d3a1a4466e840b0886132409e400b8046288c4a6801b013a00340f08263130a039400589e9024204b44db88af14b202d4059809f14ae02bc529813b02b60d146228a5482b7039400d8b430d3a355409e413b80e23132057c33b0822318c348869516861bd409d8452813f27a4072801b013a003400a883f0c3e344452880af14a60cdc02d802500e2027c5a18c1d0d2211ec2058cdc815f20fc30f80e5013a005463f85db07da027c6a8810b0d1a292c342825f017d027e072803108fa01c4264809e801725340f08263130a008c511883f04f626dc05a80b3064622bc52c800b0062025c52a80af14ae187c2748d2908f902be04b8a5500e2039400d809d068a2d0c34380bf04be34ba005c94d004607841318985064622bc0728a23003602740098109020e295c525825f017e1a1c350805702b630cc0058a35015e355c52940af867602ba0fbc1f70ac60802191c00d1a8509ee006827a84c702b44db8121024e27a445780fb0dad0786014802103c22612010c35d14ae0d5c528835114a60c141ad8a55066a104401086d51a59078600680ad136e049c69e4023929a00340118985015a26dc367894d004626140568d1c80bb346c4574023929a008c529850514a2098c19f8a551a4203941a08a57002a0cfc52a8351050a27a46a886910cfe31fc00e800d002620fc09688af00ba0de41c08c3b0ae226dc0f080b50166302c0b8428582122d82131c50514a22534131800d00b622bc1b78a591a1a2952131c0e500360274038813f99c219c2058c00d002630fa057c4110d061b5418f402380460cdc0574023929a039400d813f14ae0d742828a51060a02c4525828504c6105452d832300461b2418a83d714b2))) (q (q (ReplayFast.packedGroup 6 0xcbc65f45278b12149a37ac6f5013d2f8e0448b7494a70ef45294b9397260f6a5eacd0900bd2f0634385da8b831704150468784a61a1a5dcc2850bb52e961cf84f68d1305f43444b7f8b962dfa5d0c3470ce52e5609388a0972714c4189850896fb17342e9863896f315bc0fd481d8af220725b5c36106e508462f982108a2f15e429985fb0a2d2d8e29985fb0c292d860128cde963b2bfc0654b1b838e070c00c4b0380ba045a574c30b0b612b761e585da8e47118c08644878bc21c8a14fc4870ab60a7a378c5e10de12b3e1de8bf69587164c58d4a5d8b260e4a391c5fd0e45296e363869294af04844e04559890e15643924a5582221efa36cc1bb0db21b5c0a381f88a531624303852894a7112c1ee4a518ac215bc0ff409f98fa027c2854a4b8022005408b430d861a027a51ac479013e2fba511c5f3181117062e0855c930b015c0eb48ff92c223140968a06907f04cc503483d82063142414c1bf04a20b4415a481d8a66166a405c1c50565200e65b8b1d05690ba61748c208fd327044fd812311751f5e097813110e51f56684805a8e9704bc09888648e2b2d9422947138fae01040ff46fd8122018237cc57d0b351bd60b48018860b0c144f446f3933204ac4494305860a22ba378c5fd0896185a377c9f1129e04844de432f865e0062376c093006d1bae2c9821a8db715a42b78b928db307f4647815a8daf20a40fe46d59a6a14241a886cc8d9f2be458584448d9b32f42a885088d97142c561850e83cb15dc0f2850b0a1e0d5c0d646c9996e2c7415b46a18a1e32f40b8469d96e20f042598b950e891a56020805e8d1b171c3ea4165837a0592344c58d04361fa429446878bb20954590849e8d0b0d9c30f468386da006233fc3d106d6126233dc575037e07e233ac62d190918de0dd85750ae118be2ba83670df118b60078013023118ae1b08b7c8c47003c0de87d68c43017c0218c98876f2e9432643b5876a0eda30fc63f17a9186e1e18bd28c07072c405441581ee10521a6c349069917d60738cfa804717e401140a5814a2fc22f7c35d18ed17162448c9c88eb162423a40d581d60352230c4b908c102c606180b08a5b01cc624451380f230f2280c085187113a60728b6a89c717fc38a44e180ee08bc67186ac89bf0404628447d8c0e31e223cc5f31781051e0a38b0288eb181c65f428584aa0a12237c12d12a5115e11a8c0e88ab0d7423e427382060334139827088a70d1404286708823024c03043fd8be214321f4c3e907fa176a06ac4110142035220bc59317211056308828a88272ff40b843d98ac20e621c0c593072d0d360ce834b81ee19ca192c5750b610c8e04880368117022c5c8431f81263132185c55f0ad207e2144c04f009a15c2142c2530031098e0a38c5484c31c6c110c113003108661b08370842703ec5b042118c7e2ee2100c21101162dd20f0c71d0b39068661d80a10425057e5b2868b00c60004068415d805231ca0adc2210ad208620a1c59105ce0714180821e827f09441668ace82770f4c24c40cf8bd60c242ed80bf84ae006205dc3cb0982126205ac23b16b100de02080588047177c65a401f8192305c063401d863634d41858392803715cc2854005800a2614052894d015a26dc093813b115d0016002802b005e20fc00f840b0036039407480eb129a292c52b81e102b9006e00f8005005e102c015803714ae057430d80b51496007c2058005005e00ac01b8a5702ba183c00d809d107e00740d5862b14462bfc4a6825f0512338435b401d803e102c01b8a57016a29740118005002a00bc05781a10176007410089b714460ccc2888a4b0056057430780270036003441f853b0e261a7c0678aff129a097c0af8127039e016445740bb800a00bc00f840b005600dc52b815d107e02ec0a189b681770054002802f14ba00dc52b80bb0686056a05dc005002a00bc00f840b004602bc199817b004e006c00686730cfa30ec03788fe804702d4525801f08160014017802b006e295c0ae860f0036027441f8a53082a296c05d81a1144608040678aff129a138412f847507ae008c05f40cf803e102c002802f005600dc52b815d019e04fa100c005005e00ac0ae883f0c4e017205dc01f14a6102c002802f005600dc52b815d107e14b405d81438bd6017205dca5d146a144c00280cf003e102c017802b006e295c0ae80bb027f172c2e685ef0bda033405b40bb936e007c20a8a5b082e104c05a8a4b08160014017802b006e295c067800d002620f441f8aff129a138423a83c7016e093412a881d1006048413084d50cda171205ac01f08160014017802b006e295c31a815c815f342c199405d816a316a01bc01f00360274208840f14a6296c100837f14aa0d1409f401f806e007c4f484f517b2001201bca55006e0394075894d14ae0014013802f001a005414283f3063500de00a805d129a02a4055803701750176002801b04c61a8402e8b43068e29740d381ab035e28d45118a4b028602ba09dc005004e337a00fc01b002a039c00f89b7016a02cc053894d02762954041803718d9098e3488b6a8277007c4db80a7064501c60a18174803f0014013800d024634f2002c01b013a005400280a5130a007c4f480e700e2295418f88ff00ea0d2c52b8263064a294c1a68cdd0d222d0c19b813b14a10d36205841514b6) (ReplayFast.packedGroup 6 0x35962148bdc8f4f1e9c6b287c108921eda3d3c7a70f4a11343d640fd81fa036c06f8439192136e6383847a87c704141f18d9094b701cc33842db81a2296c16d4db78082123408c4c178c7e094460b4ae58052009c2a847378bbe179c39b49058bda100a145c28b11f7348c06b43c984160824521430b920a23ec103890884570f2457241db846630340ad8147061507560da822703a9015602a822b03b536d603b807d10b536ce07580e914e936c62ec8cb7003136be2f9825504fd01460e3806d00a136b61788c129b5701e403341ff8abe15a40ff4da9825a048443f4ad38be62b4a361c24f0d85047e248811e817b02f4529429b85b20a6a6d3c6011b4d0a6e0dc829a9b4f12c43254bab97561c626d2c57b0b3532d62bd8cb49b47087c582815a8d3b15ec34e4da1880a0f142524d9f8ae6143a6cec5c70809366e4a0889f024e26926ccc5d9080d2e562e385d1080d24964a18b95134d219e4338939024624924aac0f312a92ede3048bb6995f177c6574d978986309a5c7cb8f090d36562cb83471701364e5828c0d02fd364661885f304e10f8e1f183f50bb5363e0d78af6806b00d4270434b86760d2a6c6c6670281362e08481409b13136c2524d87841613826c2c10506b211ea638c3ef094520460338c710cf91c762cd871d0c85201640282bd10210f660d3818084bb097412f8a2a823b0d6408e43578abe0f6200ec35700392a2e1e08a8a994b177c2998ca50c811a0e08d8117078a003c3414d0b8bbe342a6c1c34f06b20e4a311c57702ce188a6c0c3cb0c7a18146bfc5eb0bb5288e12882d114451b3e2e986ce9afb08cc0fd4d7b80b601842ba8d089af3099460b4d7783d20c0a6abc2511aad35d653d88cb0266259a5b4c19916d12f06059811897730b040db82d90537160414d4ac785862b1a583c12d117d0db62f9863d06da2ee22dbc63d0bb516ce2f9863d079613043048bc088370f441e983c50ac2106a14dcb070b6616dc14d45b38c9a16cc5834d738d521cf43234b5583762d526b8c1af052d32fe64282b1056617342e982590ac615a40e586a1197e0c2400c4c7b84ae072415b4b558b222d5256ec63d15b9106620c8642969f17cc13c827304fd106e1b686f488332d3c15043218832106c1908c7b01a135be1768d308e5317f439444578aea115a6b6c149039910ee2fd843a9ad7197c3c74d6998fa1da26b3c58507253596227878a8d3b0d8434e46e181ea020c3704d6386560e4a6b0c0a7022d338e67187689abf044425785b49abb296448382091481303e3008c0e9ab7043c655c367093d31062c58caa8d8316040dc82d905861b046204d57859a0ac25c7cb8f0811355669d849e9aa7161c11d85b09a1717ec2998cac8e17145c385864098b7163c1c94ac1869e0cca3a4c0a7008e045a399c6050c711bee1218c5a8b7716ec2d98ac10e65193e3a4864f0df616ec6854d518962180438c474389661d0a6a7c5f10a15352e25783be9a8f0f0c22e843e98e31a3c3528c709a8b176c02e848f023d350e0808af29a83017c34a81cb056934fe0068025018d34f6196860c968f07145a34d3b808a017a69cc341068a086269bc6b3045933d62678134846b161c0dd823519ea07f2620c5e5188120fe096883e882b067420a4555895e1552682c4bb1a092ea62b98ba898ff0b4c63f4bff8c7a2ffa62ac5ff18a934ce1478d328a4f181c2934d33835609da5dec02917792e4e5c9872e99f7182c67d4d2f837a05fa696c5f1199534a62c283969a430e8c2ce4bf78af61662561c63d15852ea62c18bf68e572ea43954d1d82160c0a602c585180930062578c0089730d9c25c849e9837306c56243a187420e941404d1b8c6e0baa68cc355080d34461b483989a1b06ec2c382350435342e25787329a0b0f0c22c8c9e8ab304442ac4cfb8662111267bc8b913ee048c4df4cf5991e08720f4c027004a0a5a0eec1dd03d215c2677c5830a55339e617876c99c71d043b64ce18e821e725d2c6130b32111c5d24bcd8be62f3223bc57908ed138e29984e299bb0b144c2c1b5044e261237ac5f30de91fe62c687f8999b04443dd4a538bc2294a5a9c59116a5092e012824a8fa7094413f80a70fa532f617e8a14996f0cac1884c9d84b2044c1584107820e050259dc63f167531fe1198c7e986730cc1504bff87962ffa36cc2330db13266009811698fb0f2c25f8c7d1591120639d87350e4a2cd42404c9399220382580c4a916011a260e1868883f32b7c0fc4c8784c614aa640cadf043531fe0dd85dc98fb182c1988c9f18d731ac2224c79834e061228ac5330a2931de2fc871896e315ec5b845c18512047a15fc2bf036e1702639c0411a851b0e16c858103721b0a636c289022d31962b7821e96bb0b045ae8c1098c715a40fe4c618ae6142262fc73b0da60f72341c67f0d06126262dc57503f931562bf851898930b646054c418586191223bc53316c611dc2cd4be5849e2f946494c3f80be1a54022849c987b18242ed4b5d969e2d7261cc2670bb530ce0878ac8985f0cc4305858b197d308615b85d30cb5307629f87408daf06ec2ba82350dad303e25983be981716043264b1b963612721dbc57b076d2cee2c38b3a8c6f161c31b4b0385122c0a604c4990ba2196a5fec2a90ae12fde29f85b096370f441e98b1b0ae121ee099887a97e3)) (q (ReplayFast.packedGroup 6 0x2f0c1798bdf073215dc5ba41e58b2a1974278815d02ce163c31d81f10b8e174432a8607172a3464393847b12aa316c01585610ade1b2c0f28b7916e9150e51089f10b2e286a0f8c16705da2fe20f6c58f186a316a0b3c5950cba059c32c84f30b1e18ec647815d09e2016c1b48d09072e07d40f68d1d1105059e32e8167020a0d520b3c4f3107e165432e86530b1e18ec17c8167071e07c453185ef0a86320429741678be2130c167811b09e60be432c86ef16a6165432e84f10b1e059c5188397190614c42f7852307921da43b88caf0ed50f261e4830a82cf163c31d81df06d20e240b38527178e2992279c4f30cba32da466c12d1199068e0d18d468d731ae46894355922a11ec1aa8d2c9bdb31bc68e847a98b3041457f8c5907c52a3e51088d502622a3a631c95d0242271a5efc56117bd23fe2af8c62907f23fc41f894291ff23fc098812f10dd20fe41f88a0914b282c4a38133114929e637785130b2e276e50d8a7913a9144e51089db024225c2072c51301c9371631d8b0294cb29946ccc947114a049c4d441678a0a059a640c5771a5e07ea5e3cc810f21077e0ef8bc6913b049c44e4d1f820a2e0a640c5330f192de623e8591190129e6090896c94cb23944b8485b825a216a531c5f11905298659683969473165c5474a318ac22de215ec2bd0ea128a600c83c7062124563188dea8c3b17c430e41678be2059c1e3840680ff01fc51440e581ca2454074893680ff020403f4a2980fe021403e889c91eb0e541a7895491070d3c441419791ea065a513c5cd1b3127860cc818d13c125562c78399072a0d9419945018102140248bc9170a01144e0768512922f02146e249039206298c19b8a6492070d0c19e8a60832b06540ce8a268a5b296c5b2852c832f28a40cb8a7891eb06540ce8a3091e3347c61d887e90b3067451c48519baa2552072c0ef01da03944bd416b82d60a3c13b407f80fe01ec04188b080ff224c03f89ec90972cb456d407390a223c4039889280eb01d442c807980fe01e44254859913a01cc47a407580f6020c03a88588a2703cc07389168a03144c280890290a301ec03a88509bd70d7423d471d8bbe1c726f4c06b0135379e023899f02b6069c5824ccd81d233326f2c169078d378e31d8589051200626e2c07711e933c66a38adf04fd2e8655684d11561293e03b807d109529361498668947f02346ef4a39869233c246dc2070416236a519c0a11b8914262bb85eb0a11289607f847a934b0bac181489f8c7618f426346b984d20f8a34fc89f025626920c9c69f149a064c514469f832a066451241918d3e06440cd818d147d064634f8a330322293a34fc18f033a066451c45f593ca063c4fd40d1833a2e82003c1950bea1adc35c868b0d3e001c0684cf381ca33cc69182869b8f015c3ae471790ce04c438b49018c16110247cc05706e9225e1718bad168e33046e3485f825204ac42f4867912e219a408c2091021215e47c890103a2215a6f0c0931af5377e1a983b8887715e4299843a9bbb06ec2bb8570987317cc61c4c29814e30a204cc3530131376e0a4817087ff17342ec83fe98d306740778c689bab03c407a80f7126d36fe2b2856b072d2e4e1f384a2933f011c026821e8bc317845c9424b8056092a493c013001a0732442c927133e04b44424967941a259c09089d08fa31f443a84d47829e060a666c0ef01e6245252aca550f4524ee093812312751e6e666879a960f069c018494581e636fa1d8c133026225121d5c3b1075600c24b1c96311322804099893a92c72c1c0978dd4918f231c4b1812d1411207e3028d468fbf1f7c3df84ad0f711f7e25884af0f611f463e887de901b207c40682d90fe537663c182d90f25375e10387628fa30b643e846c38b0a331a15dc2bb0d852c1e583895a86db003c013817e86d70dac1b64b4f969e17cc01581a904e228526eac93b026221a26e9c13311292c8e591817e979f00b45e741af835606bc13e4dd18a7e318268ccd19080520062bf857b100134be0dd8d2e9b9f2f4c18d40d581aa0cec5bb4dcd856a321412c8c04874303dc0cc83a08c9f12bc3274d9581da02043384d7383363652408c18d10210a762e1829c99630d8465886409727113c5c94ad195a2347a1adc35b0771306e1658d7315890dde02b86dd0d52306c1bb46f9844e1be26e5c317018600626a8c0c7002605c260ac05f00c2003460a4b25964a35422a3c54717dd372602081169b8f096459642d18aee06fc168882902de1c4a6e2c0e91b22348c5784dc38c7e18f408d4a3b831a066451d480f83fa07040df81168feb1fd416c880e987b18ec61e44f182ba13c26dcc5d10baa172c6494d9181d20342370c3450dc132f617c8cbc996f04246dc4c4f820a3642367c5d90d9d08d62ba82348db715b436d4221809a08825a3c63f168d03ee07d8140959f1784567470b8bbe1c2a5d9c4b11765062e0d38c4e80a30da40284071831601c25dbc4c1176d0f361e68cb696ab0b9c5aa4b5385ce2d4a13cc5f304f109fe2f9827e9b83090c167867a95df0a2457746db8ac61b6a620c60b18811f4e2f987d2813f17cc04f4c978be6325a5a9c1bb16a536fe0cc8cf89b7b157c2b083969b7703d40798616961b10245868d50844307241104ca3815a328c5c841f183be07c41c8c391071615c213ec5f304f9) (q (ReplayFast.packedGroup 6 0x108213dc467085a159413d80da8843117456686350c0a102c1f1845d05f6189c1768467045a18d4205891b00e618144868037084215aa0afc4650b2a3354214842505f60bb4233845d045a18d4302840b07c603940af456b922e046a2b2c5650ad60e721f1c60f020a33a461880c915f6175c12d809d07c61ae4419884301d2034c0cc8d2305191a0632385e518bd08b6318845480cf082c03b80670d0208b248dc8f71286260c4508ad109d11bde04e86f6922f18fc603490d88e2223c1e4885b119a066c105833d00ce2d946ca886f12ae03cc29648a9841222a2485c90d067a242a0afc3c9111e01cc238819b02be233442d833d0416019c296867d117631a4437415f942e0cf40af45d78bae079248ac4c706ce34aa410c59318ca0e0229dc3470a75085e10b8af48feb1fd441048cd919a25aa47acc8f006d157e2af8563043523560908836914b2a344ec8125143d0e264528389128604944974389914a04bc1c448a592c2281c09089ca913b03cc07389889127239443d8597151d22264228125106d21ce131818704a609e2435c2ab05d50c8e191883e90cf03b44ab4849964234aa3a3c88f0792165c4b885428def20cc4248d2710851b3614282d518f61d1a1f1c84107c502360468b908cab0f1424f43c991aa2882039c3c900e517be439812302422192297c52f125622244d1452f8a5e2224091886a8a5f227449f45139bb615c2280c28504fd13ce097896c880f05340bf43fd8e9a0b043ba43e1923624ca1e4c081149d0ee6093812911890c2e280891683e334bc13181fa83db097c67941a194ce068403b891083d70a4c13c41a19322299a0b3c125024225920a7c123119d052e1fa81e4815f07ac37e403782ce249200bc3c90616219c52f40118b2a1974330815d00220d641dc401183e2198432e858f002204141f9847b122a005c6c1856116d9005e3308011020a07c448a83f50c76194c45240118b2a00dc008814b0cc21974366815d0b1e331c1b38b910726360c5e182e70c0e2b0400b80af1495052e330865d0d9a057408d862d05ca11f40f68183015f1bdc0e28bca80970f146554011829613cc01b8a370b2a1c5c330865d0d9a05740f8858f05ee0be4176847d0cb623d42f785d30ba2004465582d504fa163c32d85d10b8e11f425281ed080e2de4393856f072500de27986610cba052c02580af02ba00dc2c4883e815f130c0f8804b0c5a046c330865d02ba052c01b86530cb213cc366863b0b2a0be415382cd02e2162405785ef07c217c428788931b7a333c29189e9111e0f241d1876a815f052c26181f1009618b4330865d0d9a046c16681710ca60a9c31d83e107f9012e025814b0cc21974279815d0a25012e32a810b01fe194c32c84c303e213cc330865d0d9a05740a5859505f202bc2f784a50be20184025838f03421bba025c0610b1e18ec297814f144e101c02582d504fa098c0288de4829f0f8427e814f148a0e4410b8b74948b0e5c2b78b2d043e32a2057c4f30cc219740ae814b015d195632e866102ba2454279814b015e144e0308716815f130c33082f9094a018428989e880970ba436d82b680232ce42c78a4500de1954008800f009605fc6c180af072507b62c7863b11ea2dd403785610022360c56081ec948b18ec59c8c210ac62dd24f4ca1b12e325b409688ce82bf28844fd898311ee22840ce815f14b5224e02e8c26834303940b38db510ea235c0d089a690f7296443d89f090c7224c4b8886302622532449c9e9112604cc49a4a37984a163c69d8398932326445398a4512222046074881092e304b409788ae8db30bdc13e46cb8d961b64462812313951b6609286d8929f2b7c6a3827c91ab25c409688d4914b0fcc62c83fc911f253c4f847d78fae2292236c46d111e24c248dc91b1b52048c431488f825a223a464c9cd12ca049c46448e18e9e089c3b14889824204b4444485b90b623824a7c8b5025a253a289c6ef0b2e144a4aac1cb0031239650d8a850262233a43dc1311169219e1068a368b13123425243df837a1c6a1c4c129134d0d561428a1483e319743308442829719840a541dd820a31420a5c14b0cba110a0b3c8e5125e048c437414b82ce139c32e815d029631340a5816709ce19740ae805b008a0f7c0ee849f094907760b384e709e1052e0b384e70b2a0d5432e89550296181c0f8414b82ce0d544aa886707be0fb4571858907d618ec119814b03ba2efa0a5ca510712052c23a48678cb225540b384e706aa2e7c32e8dec8e2f1c5c433885f10f624724aac16709ce0d542c483eb07da18ec176847d0aee143c0ef848b0949246e6d4892090e7220409689228faf1f5c464812d12c91b360178c7489e3130c252446d8242048c439435582ce139c278802d08da0d52278c16707d60fb42ca865d069d07960f283e2869f15dc36641e584d2347a0b3c6610b2a19742c781e502ce323c0ae84f11a22016a0f2c1670b1e18ec0f281050cba05746c2847b069e360c1ca856112362f7c1198b749237163c0b381e5020a197423d8d830ac236141a78395173e00bc0ae863b05a6031c009818316aa2dd236cc13111191b2e50388a10256269a1b4c879025a246a0f2c65d02ba059c2ca84f103ca07c42e385d10caa181c5ca8d190e4e255462d856106d21b6403741f189e205742c7863b17f2) (ReplayFast.packedGroup 6 0x2bac2fa883f09e6323c40487dd03b633040bf801705921faa04cc493007619a41498aeb063e20fa01dc493032219a401d8303013204540898cc11662006448781ff0496314419141ff86062e145f48b7d19ca153408682388133064401d8099092619a42f5894b060622dc24a849711be292c3e88593070a0c8c1ad8c51070200b41998d0f0fed00ee24980990cd222dc24a81910c7a0bcc59881ff0556186401d8695112500ee2fa8c370336237c087889d0d2a180c42d807f00760d1439641ff8926064404c8669116e0bcc16b8495092e12ac46f810f05d6292c2c9838503fe0d6c1c0890b014e31446e4802d1126150419943858bd6292c31e890511d60c64053811718da011c6de84fd1a1e18e21adcc8f008e358441f41ff89d22b1c16587e08133124c0ff86690606064404c838d0645026604c88ea83ff0bcc0c886ed09260d9c33481ff0cfe12641e98b7f0a82153c6a4835b05c6045c007804710950d6e1b384990bb22d5c33f82eb030a0454156826102a605a4672883e83ff124c33481910dda12541c3838506fe2fec0ff82e306b620fc1c6cbcf18a10d6e48288eb014e377c08b8027001e013461641ff8cd20e1424a86ed06ce0bac435861f179e07fc628883e83ff24144758af30a0e09e20c8c493032219a41ad88b711be15dc24a84970c7a07fc08a8113037e2c3c6608bbb071a00645be83110a0a1c4a0ffc57705921dcc0b7868d192e31b46e481fe8a7b2014164868505b21f921adc493032219a4181824106b602642844191892618bc334863d116e125c31282f305d6125443586190bea044c08a8c0311be064448e8ce50a850646311863d116e125c31285eb0aee183c24a82f3039e2c8c43582eb0c3206fc2fa819107220c2c61b82310d5e1c2429e834706922a9a312c5931bb9186631286190bb5150e61b84f38a86165c27941fd83fa06ec175477585861a1616487748c5f0bcc2bb863d063e0d9c47f8ddd0c3e0baa01dcc370c5e074c46a88a0807300ec01c855c8c5f23440e98a6913dd17d65d08a20893703dc42c444f8936113c22487fe89371ff422687fa89271a14249849b0c5e237c55b810f0d2a20fc472890d19d220f4628825b17d21f4c44e80250c06098c5c8834509a217d403a8cfd13f51a162498ab7093618bc34a883f198a1a1455b8113022a330448d4685956e1a54472858511be043c2ca868505e20bcc2d2807f10f62a3c0cd8347113a180c26888a103a61cb2301c85f0262287224dc493156e044c31e849b0c060d9c413449b8936124c55b85c5070e18bc2c2866306fe02d448682110fa616ac643860c8937124c1e2862f156e044c34a8bc90b0a0eb41d9866306fe20fc46d849b197502d60e282e30169126e2d386848927254445b849b122e161c47a84930ae609ea48bc49b12a2245c46f82eb0fa2252a24dc951116e126c31e849712aa08ec2c386370d2a20fc41e80a7060625c62b98aee92cb2ea430649558936255434a883f107a029c4b241519ada07340a8827892cb18f42c28c6d0b5226924aac951116e090c2ba84970c7a16141928a4b18da029c41f8c8f072e2ea46a4495192a2126c31e83670b0a12741e989550b4e09ea4aac5d10bb20ecc1d68965169e00c4148895492cb032c1c44951876631342c2863d12a220fa4aac2eb19750dae13c868d0bb20dac24e49178b0a0d9c2ba87208fa31f441608dd90ec9126e24d83c50c7a16142b9891692a3029c2d38c6c92972a5454984d1141924ce2ef8c18924b0cb4514491d8c46246e4878018922f31b40538bd2921f17c418b8ba6921b3394485c695107d23d61b3849c91d717b45d3489d913a36cc4c148e79512281c2668a8c91bf2a2450384d1150922de46f88b7099a133c55348df943a287c2658a1a91b710d457b8d8f04220694677860c91ab134446748b795561344557449b878a245424d48a9814e31b2439c63d1681217e468869513ad216e472869513a908fe06180c5003208fc0b248278b42209a42ac575165d21464a8812d116d0da61b48982909f216c47b4843829630c2104c209106720cc103820b109d20ce4548854841320ac0938209040e082c473420991d608244d7482b91b6252c10488de816f02dc63d8955056d0cde4858343066e243a413c5a70ae11f8e1ae83590b611d1e0db8418873b0ce419f8a9c810316141ce407b810201ec45b46f78dee27c403e88a08def020403d88b48dc3065c6618190848b15143a0423f847e09140184035841600d22c8c00f193113a6413882b16ba1f8a0d1c591038a068c11141e183c2191a0afc2f902bd034e5bb84e901a6028448e4627965a29720afc62702be117425446358b2a19a20afc15f0c4f16541f1c2ed1a6219a20afcacd0c621174233860502be0bec31386350c1e102c1f186e114f201043168b730ad51b8613880c919d21bda1f1c3e30e8d1ae626886e08baf2f6c43943cd81da214210bc12510bd047e027811e8093012410b4195833206520b5c2d302d501e6041807886cb0d941e643218b860c82232c1bb1af911160428d72885b15e465244238c162fc213dc63d1635033e31f80ce82bf057c22e82fb0c4e2b34302827b084633a42b588f4884320c446a883a84f71174566815f07060e1c17d8605088a17541e78c4f191e309c01b415f82be11942ca827b19aa))))) (q (q (q (ReplayFast.packedGroup 6 0x6860d0891b1171219e2138d1e8ff727c447b8067141918e601a8d7489c30bdc17f883e806b29b452c8907118a066401a40ef81de03cc43340ef93f603bc4a142db8c7223ba000c19905321fec1b4884f09c2000416d41ed92d229c451681ed131d246e61b819109a2264c523862f14e9245e53689c1025622ea461c57515d122be48389cb14f6064c01e48ad9012066437b82310d5e1a3c4578879930621e409189768e970bd417686ca83f71d2c38981fb024a22e23a5ca6d13f604944e0446f88de1d2c45648bf917e230a06cc3c301b1225648d89171129246e09281311101246648c894911ba18bc4a6486b90d62562456c8ad13ed245e095899a80ef2e0403e807710a5244e61187c0921f056c6868c2491db03dc077895e916703bc47648b1820635c2265c8b11372048c4f6418f9376048c45940d593d6279c4f789791332277c0c780eb01a912b654184cb095924364538949025a278a485c18d033228f2484c4d1067e0ce454d49058c7e2ff2479c20b170123b60748918851703a41454891902e1844237437986f210f2430c861112107d60f181f50ae1171e2e385cb087d217e462885f139523ae2a18347156107ee4bb88ed137a18bc4d941478376051c0fd48e794be2424537898d0c5e290a465c9d1141a048c46548db93ae23440918a1c8e2b276c0c8820b0e2a0486268896f0242275a38aca1d0e2a36aa46ac96f14ea28bc0f6899291a70d1419c8aa4919b0da419c8008885710ac5b748c792d604844e948b991ee27944c189fb0c5e27c212fc98304be27ec6798942868723344638aa906862a7a43ec3c31b3a2cda2a7c54f0a462b92436c87d10da048c496487d825a0484445486190fa2184091891e90fb04b4090887c910b22144cc4815902a22e21a0c8d314320d0450848d3868a0cfc50948cd868a23320a3cc0d028e056a455c9ef0c2227d21e6c3cd1baa234a07ac9b1024622aa075c0f501d52266502889913912296452897c91a727e407780f31281233619f834715450cee19d83411531231e1a083491541230e1a08a7c902f205c50248bd9392230c093895e81e322f449c80f1140922fe1a2833f14fd22f607a80ed12bd22e66318a02916b31341208694915f03a406b48ad9ba624da3fac6110fe9229648c812d10ed226609188c2912725d4474862f135902de16a86cd016d22264e3895d024e2302442c129126906960d28b04902f257c09688c2902b2054092812f125520564d18129127d1c4e48388151315059e38981668ff720fc3fd884f05f2205a43fca4114f60834483487191e6280410689e290d727f409688bc899b3324669843e85030d1414040d9819a032c61880d8899713342658a0290d30f14201485f824e258242dca1d11ee082c227485982022e0a428c94d115e049c4db484b9a12311236bc5870dad20ce0df8dcc905725bc50e812d11a112b654384d11411078611381e089030f042568480904717e42ef8baa88e7160423947e785920b0c3f348178416223a40aca590c5e2902408c05f1a7e0182404c9f1137a048c45a480793f6295c4ab47ff92ae27ec09688ba8de71bcc092813110fd1ff645689b50246279a237c8b908de27da3fdc037054611c23f5c6010fd51f6616482cb0fb109061208d768fef089c0da81d68fd717e440a47e59a920e52309c5df0c251f862f285df104515662ef85fd049e15645f346e78dce2b3a177c7450cd6308a14dc2c316260a6c3a2866b05dd156639a8b350e760f042ac46d19a6e1b4214fc6e714a50a7656c8b35102e044414e829e890b089c38e4483975e2dec10844198c861cd459a8111090a120c2ad85c3083118ae2f3862a8d1b179c5f245ef8bde1a323efc8cd142d1f6e08287e308f5144e2b98c611b3e167c28947d198c2367c2cf81de8e271c4c0928129128d1c4e498812f1351059e4e6816714151c266de86fb820a220a0a7ca1b029e27520bdc17b19191bb6442893b11320484434468d926e2254093899a8cff21444f943b1918e0ec4451812f10e119560e4825702a518e6415812d106518ce626805b008a1952317c077102101a658280688c47270c4ad8127117d186645c8953024e26fa301c63d0ac2159c3ea440d881e10344bf45eb8be6324a2a7c3511a062c1a2a6ccb30939097e4fd894304be27722a5c54b0a9200c201ec03d1b0d0ff615e83fc882f0e4c20b83948a870d241a28aac8a830cec1a48a908a13081c0c68b868a0f08ec04544f391fe0c921efc5630ad216c2163c63d06ce0f7c42a42bd858e0af2274c1bf0df5124e31f823317be23fc6ee438d8d0e28521c2c2c905961f6a01dc03b0f150dae16182c9100d0d6e125830284d716a418141ff85860a6a075c0eb01ee25ea073c0f301ce261a0c8c1ff122500ee135819100761f7c4524295911220ea0c8c03b052a09ac61488e703221f7c0988a1e85570eb41d98af6852b20fc135831f116d09ae01d84c683ff244426888f68323234c46884cd114102665d487268077026401d83890d9630541e28c3e813300ec2498389013206445268cd6832300ec2498389013219a40c8836b04d6300a0c8c63d0196033400a80ab015200b430c831b0a110266249803b0712026448a88b6813318f41b38d2b093a172c2e88bcf04e100ee01d84930132237c33482fd05e229343198295186e) (ReplayFast.packedGroup 6 0x11ec1f580e30e5a019c19b4003839e16142ca83e103321c5c03f852f064a08c417686af0d5a1ad43528b650dc6000c1c7806f02ba18bc1a2834b07521fcc26883971135000e0cc8d2907b22184104817500e2000c03288d7109a04b446c40c78cd2161401a863d018e03562b98bd4818f161401a83670c7a031c0fa8302818f0d9c31e8d1a815715d42c38d0d03f61192005c00b110a04940978920815324241a04005800a029c08b804d006a18a42468d43097e00ec334887305a9001601a8005019612a405588f4800b19a42ca81e3006a02a417d8bd905ea040467580c71566022406a83fd1aa2001407383f9115d039e5ec81010cd20bec0638ab319d6022406a8d5107fa0014334859507d222ba06ac63d030213cc29f84cc815300d4334859503c6332431e80a90312039c16a83fd06061b2c1828cd309160fe41fd83e301d603d417580d50b56209c10a81b081eb06ac63040e7815200ac063809d001a062401380350cd216540f18cc90c7a073c2ba80f505da05b451884651a5601bc66983f907f601cc5c181f10a8a06c4292817904621abc356868f16ca07f4073872c83fb0cdc0338c3b0a82273a0bcc073120605e433986710cfa1a2c47888fd1b22238a0f8c63d005613345c140e781d6039c265417981d6039c4f740f583fa0c0a054c0350cd2078c31e80a905aa1b2c24583f907f6144a06ac203117e01fc5c040a9806a0f1433481e308320c0c0548cd311e902a6334863d015203545ad863706fa2ea206ac66901520f1422d88f50c7a122c1fc83fb0b0615d42b881c10a22073c2ca8cc903e2117c04e8aff0bee14f41ef851f00fe0cec06a890b04621abc34786a5099603d40bc87930f060aec3b944cb93f236444c040d5831e035219dc07f01d6132c2ac86b914760cec396455993c2283c39644cb80fe132c35c80d48a7b16ac1bf8cee8a470f7c28f8d2888bf249400c40a9878a19a422d88f508be02a41e2863d07f6176c266c4bf0c19117e31e884909160fe41fd87d088b706f443944198aea0bb40fe41f98c7a0d9c61541e3806a204433481f91022078c43943f5802e06843b543e987f6367a11ac0a71b9107e62ba863d03f2160c3ea8093175107e6676830305d615d411a81bb03f100460af8010812b025467543e391321a7c098812511150e5e093893c8673249c065425f8a0a07da083c08f020d091651c8a84830302a400981f707d2315c30e40438f92010c3da41298b2e14ba01ac0350f0e1dcc3c887830ab21e22021c77f0f3e15643de4035898a010c0948d8b0112025c047842505fe0bd418082fb030219a42ca84a507fa00d453d4129898a04a20fdcddd198507be00b8762830323fc5ef83968283148c30c412980860bfc17a83010e0e2f6417d811b0cd204a40a08cc901f610dc10980891a522f7c25283fd10bd050608d814103de128c42f8d7507fa1b5c29e41418b0a2f6408d84cd0202050455980c70112004c252891703020cc40c18b8911ce14f438941819a5224044108bdf03020ff438941298cd2010c17d808f19da161408d81ef094635ec4188837025221120f7c5f1094a2f420a5c427108503366ec87628087046c25580430946033436582b90f0a1e0c3b987890bd21062066c14b019a0f8a0cbc25f11aa13443c540cd8086128c0a582f905ee0b540f7819305da046c2c280cd0dde03bc2108967191e07d41bd8d7b0f162ef438a414b8086128c08d8389019b032c5b080cc8087046c021814b05ee065a0a5c0430236052c17c8197894a1b2a0a5c0430816046c25287e90d9600dc16a8cc9039e0f8c2ca88ac8087010c17b811b094a0e24043c435001a07a402d404383f635bc0fd82d503de073c17c82ed023619a42ca8043084e10942148d89032e021c0498dbf0296064c07286ef13b61fec66d8339118d065e22d845f0b0a0be41768031048a065c2d58b07121e00fc6df8d7a832f07bc17c82ed0362323c02d8b5b001e061a021c6690b0a0b5415c83c31b12010c013808701262d6c19281971992186a0cbc4ab07ea0cc40c2819687eb240463c8196808719a42c280430b560fd46648bd10b9235ea1fac5cf078612ac220838f16b6016c00783d9032f06840cb40438786010c6648bd283f7046c0fd845f084a1e6c04380931b7e12941c483f510cd1e6e252838919be031a0fdc4c50cd207ec386c091048601820fdc11b0cd221941e1830305ae20940138025010e024c4368531094a0e24063801303f6110418e83310e1a237c2f8879b106a2e0a0fdc11b0c16060c0fd486d8b0a0c9425288110711219666484a50711209618182d70cd216541e1811b008614c42d585cf08820c74198870d094a237c3cd899d13921ae44e3470d900a1c34161879c8b9f16142e78d7a80871614030805b0aea0c94007800d00860dfc60285cf08810b6e105820705b520364ae88c1025a280a0a3cccf028d1fce4438929025a2682317c86d1b3511b62368d98899b172c2ea85d107862c7214ec8511232224c093887710a618bc4534197901a065a069c875141e034a0cbc7c112261cd455c829d183e209206cc0d9099901e60cb88e500f20d1c0bf841511be21fc3f944158d222d0c20a469193f604c445d44158d221af420a80d71325148e291812b0266248a291c865025222021ecc52307b122e641f8aeb0605)) (q (ReplayFast.packedGroup 6 0xffc66080a7021e068c293830900322fac472803f0fba0e8c1c2403f91be00fa04ac4fd112d021e0018001107e339401186690cae01e445c808519822bcc015802d0c52029c2498c13011605fc1ff80870a5234c40018cc10e4e2982043c1ad0aee0c5c6f14085979e2bca03cc0230cb219a2011c001107e2bcc071802b0c522bac664800309d2197c01d840b004622e46608cbb047616b4283817100f22a3a011c83f0c7e008a03bc87b151e066c1a38073088a1cb46ae82c503a61a4424d88d08067167c2d28aee8047029c2c28970801316842d38aee80030bec00080090046339401983fb07ce15ac32986688067008c579802b0012029c613862d0002000c15182a905f219a432b821f02fe07ba011c5890012000400182a90c7e19a417c82f70ca6195c447803313d2008c613805d0f1e165c1e484fb0721008e4f4888f0ffe066400182a308e219a4154884f043e082c01183cd10560d1429688a109a21daa019c7ff111e000c15184710cd20aa41c3884f043e082c011803308021e2c4158d31089d00ce001866900460dec48284fd079220ac3088770804700443b7400980e2000600182a90c7e00246728d4d00660be417b865f111e1bdc3ff80ef098e0664205806513d20004613838f015a23343ef40018006353417c86f719ca223c17b85950546000468380ad086e234c01140338012339400182a31a9a0aa4167863f092e044c17c82f7104e01dc447807f0ffe27a41e4834700460214019882b0c2213446e388a080671f04308882a80471ffc0cc84710b2a000c427800119fe0f3447940098b2a000c15482cf0572043c31f84ab0012029c5798aeb0c5200ac011862d184e04640b88033009e162401f82f9104e01dc0c98c37010e361c0c8403f8f7618ac3bd40238012000c154863f091a125c17c865f104e01dc043848d007e01fc57980e3004a18a4575859500060b3c15c84ab11d61b840118b9104061b7c5c08c36804702d40118c37032217d4105844480471f043b580230f85021e3148aeb00060a8c4a587c1152e2a543088a6e807f2bcc07180250c522bac00182a3059e00fc5c885731aa500fe549807f0b2a2a9c48886e114ce150c479400980060a9c154863f007e0be417b865f098e162444787ff0dee03bc0cc806513d2186c2058d07083e10941b483f10fbe0e74004406586f6209a01fc00305460aa431f848d092e044c17c82f7104e223c0328077007e021624683c9111e1ffc0cc89e900fe000c08a85951a0e03940378203045e0344357406f80de12fc0ae40238b02008a03bc59f0b4a2412032c595000233fc01fc5f110d1000623887ff01ca000201ac00f001a07046024003806a000c032803f00ee021404a88110d96122c038863d0b5a091c11d85a30b5215c46ed8d4f06710216001824300e200d203bc003006a18f403280a700e2168c2d48c6c80e3130c334406580060c0401a84c3006a000c01f80650e1a19a2032c717091a20fa01fc2f90007000c0328107010e019400181e900c200d42618669006a01c400182f70712122c00581cf00ca18f42ca85750c6e00fc03b88150616021446181670352066c1a3829701c61cb2042c63d03d2167c6bd40778c7a1684425402f805a00bc14b407180ca000c17882f71169019600180350c7a0bfc17b806515d6040c365885d00e2194c5c140718006019457582ff05ee1b2c66b83f910ba19a44588c6080cb0bdc17f84e112e61c5a001c0350986000a010c17f07e900161228a58800719a401a80050006023c31e85851af5001603885950006001401a8065028202ac1fe8851033201dc44480850042022407d8d8b116622f41a280c704062e02063c5850c7a15cc5ba402187fa21444448085028206642ca80c7004223b445e834511e60bd4311402187fa031c42f8851111202140a081990b2a1c1c637802108520fac45982f50c4623cc01e833f1389031e46e8853024e23a203bc0ab00ca01c40018005070e0ff45598109117a05043838bd9042622cc42881990b2a0bd42d588c90692031c10180768157019403880030e0e001401a8bdf0aea23fc0fb80ab09e6097c2818721091212a420284bf18dd02ae001806508ae01c409c800509560e7c5598109015616ac063880506d61f9c2c0865105b21a12063c1410c4622f43fa88c88157115c1754071800631cc01a8495091a292c0018707000a01c403283fd0156039c6c58089018d039e6e788c515020dbc54240c7806a1234001807105ea01941fe8595000a18e2055c00300ca01c401a848d07fa0e1c002859505ea18e2038c035091a125c0018bd90c7a15d431b8cb905f6203c65482f503dd019e164877280cb0bec001c669000a00d4001848d018e20fc16a80c7006a000c2468585000a18f4032838706fe1f7c2ca888f0ffe066403985750b560f2419e81cf18da02b4072872c80cb00d4001848d000a031c41f83670c7a0bb405581cf0b2a123444787ff033201fc2c289e90aea20fc24a8a4b06ce12fc31e8c6d10e6077c05680e500ca00a404d815d1b9e0e3c3c580a90e59019607285950db60264396833f03d9000e3348005018e1c5c01a82d50b0a0f842f780370e2e0d9c25f863d039e077c31b8873038206f400183ad070e0dfc25480730bde06642ca82310d5e00dc38b85ab05da11b4376834d0c5e) (q (ReplayFast.packedGroup 6 0x38e1f7844281af0fe4254408f81e6035a01fc001059a01e44b985690ac6014412d86690b2a0bb437682f705f217bc1f08199011e01244308207016a08bc35786bb1a0233341e68429007d02d61c3807e811f0004166807912e60bb417c83e105ee17bc0cc86ed0cd216542b6825b00e6023c10181c3038e056c11786af0d7602a407180b509122dcc26340e387c217bc0cc85690ac6000412d8439031600fc236862f079a184414640b584b60f8435d80a900e617bc0cc85f3187217ac68a878b086e18bc1e6834b051a1fcc228803d10ae1cb2054c5ef01ca2bc204ec6bd0d6208ba047c4ab0572031c04a40798ada00042f9825b00f200dc1368269014a1fa404784c70816107c43c889d05f2202447d8af0811f15b401b856f0ad2158c24e8d2b0ba209c4015802504f62dd417682f9080e07ba03cc5690ada158c00082cd00a217cc1448591022e073404e8255015a029c02e82030cd2165411d888f05ee1ffc13e80e5033201e41c383df13d201fc282853f0f161834218841f01522e0203cc88f033201cc11786af0d1e36441b4405185a6000200bc4891725000e31e8aec800301e400b800100060144172808e80a301e400b8003190a000431f80511a82018402f85cd004e05c4334801b0b3e169468440518cd2000c0df8051094a122c31f885480f301e4278805080f3005c00080030c7e0bb433482cf18f6017c00681cb180a15cc334405180a2005c0008003011e0b941798078811f2b5431040798006005c0288001156e18fc33485851af6024c047886d07121694419881080a30be40018001191e0144172865716220b3c20882f70cbe0bec00b8c7b00c2017c0138025001a05fc06d83f50f1e057c0ae405180060b3c00b8001191e0bec33482f705da0be42088c7b016a018402f8027004a0034022854d02fe036c26383f5084a34a200bc00118e6000400180170cd20b9434a82cf1169005e00086950b12000400b88b500020104028839b0e61014617880030c7e00040df831f0cbe15d40688c8f016a3704131824300f2109c02840798002000c31f8dc104860c7c2c28575064a2bbc281805c80a306843c54017800600041678694800301e40008003002e2b54028870717b2038c59e82b30ac60ac42e68c7b02e203d428540e385f601460008003002e2b5403c863f00a22cf438b82b10b9a174c12c8b83086a0d6a028c0010006005c63d80790c7e19a432982f905ee195c0738107038a0ba4588821b0b9a09645c18b1d0056060c1c580e300a21fa2071c10700f2000c33482f9002e195c588863f01ce194c00082e90b9a2e0c1c58c7b038a086c015818301c62c7412c820310861924092805187f2014422f412585f20a644048199070e232c37b814f11b60b7c1a286c70ced041e03c80010006005c56a82b901ce19a417b878f0ca618fc42182f9020e1ff403c80030002005c56a810991c21e3a083c7630f2223842be871d0a6218440c788aa81df1e9c26084a281cf01e400186690cae0be4000801718f600dc1f086ed0f1e004408382e91622039c2e685d901de10142544107820e375c4304107830e2e6423a846d06fe04a200bc00300f2005a07dc6f3060903d665f855081df13f451f812908d9039e38f84a480f3197c03c40b78f2211343c340798006000403c8c850c7e2cf405b8bd905ea2f5c180817f05620acc2e685d304b2158c2b4885917c605045e28067053902de03c80010d96021403c80010e2e1b2c66983e3000613a464280b70f4e0fe42b986a081bf225467b40d781d203dc4c040d1967e131a063c7910bf21e4a03cc07919920bdc17c82ed00060bec15c8595000218fc14c84ab018e102c56484a51012052c3f481991196227443c86f70516035c34986b30d8e08bc16e82030bf20252063c573098e000c000807906ce161431f8571156a0bb463d82cf09520fec1fc86a0816f0fec25440ab8a46183204ac76308e61e4a03cc2fb000200dc03c80859592129203cc573098e0d9c2c282f705f600042f782f907c20bb4376800318f6165431f8b3b010a037c6b2802b004a038c317817f16ea01e403982db0fde11345b440858006131c1b385850c7e15c415281cb16760bec000803709120be41f082f70bde066417686ed18f60b3c2ca80e5010a18bc04a807f0b6214bc5cc834510c2081c5c040958b5611b43088790810b110c05b83ed07d6176c69e831080f30f840cc85950f82184423685ab0a5e0d1403f86de807f1f8c5124023809e125c08c40018b12000200bc2e50cd100060008023007e0c0400182f50cd2005c65c8047170a130c5e0401797b2000c17a8cc11a8619a432b809502e2194c17f814300f2031c6ba80d10fba0e140bf8017010a043c05584c3098a0f52042c3a3010903465368a5912c223144838a2b04ba074410587ce818f000c6a18abf055e01341158bd281570e145ec8707027212ac1cf821306fe135c22084c30e0a1f6439c8cd90fe102565ef8b0e80f319a417a87071a6231ba01fc023060200fc0118bd90002000c03c8587016a07145c2838f0436174c44b8abb0b4a2e8a043c2c905961d32042c96d0266233a03cccb905fe16546a180670c7100fe17a80238006000441f802319ca01e445c808515e618a405384ab0cd2021c1258b8507fe02546cb883f0c523394579824b170a) (ReplayFast.packedGroup 6 0x18dc06a401780061c340088007052a001c0008011122a0e240618003191e005c175830318ce35e40c2801e802f245464785f30b0e005c00d8061004e01cc2b18dbd043a10c41988d46803715d40b28b2d0c6d005e2c38de08023000c00b80010082001c00d80110fa63144012816f00b1004600180410022024402d40118006005c00d800700222b8433d8694802300040018017003617cc0118007182e2fa40538db7008218fc128841f188a323c255830305ae175c0d080108047006c05380231b6e323c003831f013a00ea00dc00700022f3412882f11b5a188200bc0030082001c00085f31b8625cc08d81171496323c11a849504aa36bc1aa81a9002e006c5ff8cf105e2007c0f38322803f243c0f7401b888600ea00bc4031a32042c0384013921a258c438820d11ba04b442940098236312c57e40038cbe001c00186cb010a001c001801f0d9600241f180b70f1500261f784a88007162400482fd000e000400482430476004c019801711ca141c03a801f014e09ac2d185ad00062a3c13c834704c6006c3c5803b11be22742058691033a105200dc0010be6316420f805080070a241298251039a000a00bc5af0011004e1798009800e002436584a9000e004c000830300121b2c00f85f304de0fe46cf4013800e002436584a9000e000400f80090d96005c009865f00360394108401b8012000400f8013000e1b2c1f782f101be0f8c075865f04b6165417580fb00fe080c07340138002001c00486cb003e0fe42f985ab18c100262c48001000e00240098afd0be6007c1818265007e2fa432f883d02062b8463380a718962e9c00d83df00de026c5a2401b800217cc2d5801a806720ec42281311059004e003801f00120c0c32f80010206099463380a71b86008c0248117104e011c0228b59002607ba004c01f014e001c00085950b12370c011865f05e2002401988e5011e09445f4827904c601bc04e807680df001c0238c2700de12fc01d4077913a01da04ec6fb1a51023e2c4801f014e370c004865f023612fc022c0a7022e011c003803b0e12011200fc007107e162438b400785f6001a009c18502fe004c00f40738b0a2f52028c0730c19000e00185c0808b012403c403d887210cc10840118f8224cc3e1400d82b614944104007808a0004006827504da014417682f9000e18ec31e8669094a165441d88371082064c423803d024620bc612882c800f0004006827504d2001c00b84a907f200042f985db0ca6367c334400785f20bb40228001001a09d4136801100a217cc04786570ca6079412d80a5000e3094030805f0822087c1b683f4800f20243f4800710f1023e17c80450002003413a826904da004402885f304b619a404781930139001e0748a33134e22344d581d1000d02762ca80a5098e1614218841f00ca02746128dbd17a9027644e88090fd21bdc0a7809d11a61b7a04ec879029e236c51984d1134d023e1b380450cd2004424e83cb0ae601e2038c41f08f501160068001059a09a42f9811b1b8612542ed86531b8600042f9800d04d20b3408d84950bb6029405380230b2225cc3a4826d002201145ff842705da0be4334882716b2061c1fa40458cd20be46e18001059a003405380110be609a408d84950bb602940118a4b12e61d2413682ed104e2d6469480990df62e9c628802d066614941fa400d801a13c402240218ca60172006c04500a201c46128011015e018402f8411001e003417682f70cae087c6988025004e057406e8020808b0be40224079913e0342022c2f7002200041668669008a25cc252863d00f10116176801100a201c461280010cd22d642f9869500c2017c20886ef100e01144ed8199011e131c6948421084a10c421b8267032d023e4ed849d1a56345c1e5878b1296048442d4071811e1294038808f013a02a631e84a4813b197c00082cd011e25cc00884a500f32b2403c408f8022000416685f3006e370c176847105f2223c04786690cae194c02e8117008e267c427820b0ec5023e01b811b1b86197c25f80798ae6034201fc56d083e00fa039c105110637ac295403f8ad2158c3ed40118ad215b42b1805117aa0be400082cd0022012406b803f0ada0294134826d00a217cc12d865f0ca607942ed80170fd220240cc808f00e602d414386bf10f228cc3c587910cee11444eb40738ada012400085f30bb6005c404807302b60422039c56d000217cc2ed8aff0ade053403981c700320f1c1878271179e0e02039c14d000217cc2b18b22809315a42b685631151004617c8001059a014401f807912e6035c376864904b60f8407982f70bde01cc0248861040e1e3c00883cd1a021adc35382e080e70004166803f00f225cc329856d0be601cc64880e10b661292039c07300020b34028803f00f225cc06b80f305ee194c1f0856d0be6096c08482030386071c04e80110c5e03bc1e384050bb60c5c366409d8bde066404e80a881e7197c01f40d78cb200fa03cc5690ac600042f980370ca6371201fc56f0ad215b42b18001059a17cc03c803f04d2005c2ed80d7040219a44b9838701cb02144b240d785da00042f9856d00f200fc13480170bb617dc16682b909560be433480d702b6025206bc973010a05342b78001095603940e380ab01ae0dfc25480c31451039e0cc822f16ce0a1a072c5f70129)))) (q (q (ReplayFast.packedGroup 6 0x17621e8ca3072900be08982cf0046304a007c7eb0c92129c31e805f005e01cc2f98bef0e9e0b2c323873d0e6a1aa455c8b1305ae003c00f84911496164c1cc8393008e045c142805d197a18342928c8d03662b140aa86d91b5d003e03086fd004e003a039c7870fd615ec31e80730c960d9c2c98399191e007c598862507fa0b5440b840f114900be2538be9007e0b8c2488b31022a010439e873b0e1e1b4c5a3859306ae0e4c035831d00ea157c0b9802f02fa0cb41304075807e045417182f905fa08dc660810d00620c9c130402f805e31543e287a9017a1eca038c2e317d20b3c45a801480bf1fac324805f00df033414d878280bf017c034c2cd04a22b4c50a81a905e236b45d78cc10ac6104a02fc0730f221dcc2ef805f0c821cf439d86a90da601c466e874e80bf1fac58982d718261734665405b9aaa007a02cc7d7101a22442cb82fd10c501563ce87a90d821db2026c6a90e1e01bc271803d8efa1d6466e876c805f1e04385877c803f1c5c297846d05f2007a016c2f9055201fc375817318aa19cc3e287590efa14e40ca822902b2067a010c57b005e193200fc59707c1002e253800b0cca136c00f8ce9079610fc21e860b06a2154455e802b18a1007e330800b0cca136c253804d007a007c05380491496008408b401f809a17cc298863d0d0e0d9c25c801f0ba20f441e9827104e600b401580250aa211e42c583930a9e016427f827900aa016a02cc58b0c7a07e45ba81c70de9015615c82ed05f209d404f80590e9e157c2bd8763090a00ca028c2c30fc100f62f9863d059a00fc12887d3007a123c24885db0c1a13fc28d861e809b032c67283d3195500fe40182ed0d9100be300878680171984253800b096e0f2c332863d005e013402a8d33007e014402f802d05221c8c2a88277142a02b427f8af90a3a31b202fc731087e10f428f8ae515cd01462f983cb0d0e1c5c24f8bff00a101561e582f7159201542e9825515f210fc1a880db0056327c2a840558be606bc13e8bff09fe154436a802d172d013617882f305da2f3450a838d1a660bac12a8af9022e153c1a8804d008e154428e821c805f00bc3c7403f8796200c56b81131982124402f402f8f261994005803f0af614c425380550e6e2c5c1128303005e31f45c5405f80320c441a8832f171606b41814055818e01da01fc665094e002c25b803f05aa2b242308c7d0aa20d3c01587310b8d00fe25b82f905da1b2415382a9092212dc364811508c20d9463e807504c231e42a8816302a500f6401848f0922023a005c6650a62129c31e84c909b6198401f8085007a34cc005848f0922023c525805f12c634cc2f9853100b2016c03480cd0e9e0b2c323873d0e02369411283030122011c08b850100aa0172048c5910be6333c0ad8cf1034a1484581408f95ae044c1088cc10032183428f831080d32ed431280cc80bf11e434a400b871a1c5c17e800b00b211e400788e0807b00fc04284a705720bdc17c82cd05a600f42c884a70a6218f402c874f0c8e1cf438086f90ec6379c3a78a4b0be60a146a2827d00ab18342908155191a06cc60d403d8d0e09f40aa81af0be614c402c805b0fd615ec3a786470e7a1cd435487011572075402a8da50b321c643b18229001e18bc1a2803d093e16dc2b785670c1a148410d403d8c5e0f346dc810d007a37a4573403d99f200f2007cc8f00be01840ad800f00d1021612d84a70c7a0bc417982ed079a2f3450a838d1a66292c1758b31050a1244047810d008e01fc431846f01360664018833519f900fe01f8084811f313434a8ae50b1a3772042c53100b2016c3f5857b00ee02141128737162d02163f5853106060a0c39b86410e761b9430a879080ef0b5c58980738e8a19ac020c7370c8100fe2538041092218f417c82ed057201cc01f82d480e70ae42988059059e0aa403980758b260e4c2a7821a80e7191c39e873b0d521c04369806f00e21be43aa8b8f0ea501c63b08769017a1d9a037c7810ee233743ae405b8f9a1ee45c787ae80b31f243da8b8f0f55010625380410e2e323c00fc36719560e641ab83d10ad2007a028cae50c0501162fc86148083129c31e82b905da1b2416a8367007f18943c78793018e033439b83b6807b103406940338f421eb4360877080470d9c56b82571b6100860238357003f07e43f2401b88b221f200ac2cf0925004658a85bb0e3100362de8320800f0c8c1c44003800e00040018015001a004401e8b30801b0004003801500060034008c5f30c76029407e8389142a174c2f584c1094900360068010802b000c00380010be6005431f80a501fa2f3200ac003000e005400d801f0c7a129414a401f800e000c00a80010be6029407e8277142a095406d802500c2079c0038003002a00042f980fd014a285412a80db004a35ec2c389a4803702b46e440158022029438b401192e6029441f40038cbe000a006c0410c7617cc010811680070044003800d000618f42518294800700342548003001a001c00883890002161460a8d7b004a032400a8a34801b004400180070002003400bc25110523502006c00d0e1a000a006c0170152005c00684bf0949003600380010be6000c64780170956131c24584890b0a35ec049815d1a520264202801b0606031c13285db0156183400688730e9e0b2c04a401b85d6) (ReplayFast.packedGroup 6 0x1ac620405d804a33ec07f874100e2115459381a7023a15942f8805c80e318c43a040258e820f0c11683cf0baa2c9c2c5802500e20e4c596817d072615845ba839480e31d042d58bce803b1d041ae8b27034e162c6828463075600c41c98395003a15840358c4104c6172c287406f99361d0200dc2cb003500d62ba863d006a0b1a01ec4dd007901860cc819d0b35017602e842f17b9005617181db191e005202fc2cd04a207aa02ecc911615016e1ac8c5280ab2e345be40518c0a2b72026c00909ed011e30285ed0786176a021c5df195900f626c8008806712cc3bb402d81720172014c57503e500865968d630031007e1e7817d0c4d006e2be81e0802f18145b98210801313ac004401386260862005c177041d002633080130012002c25384db002e0f2c010401789b6004c004800b1a6a129c3328313002e006c01483950042323c247830d003d00a6037802c804334d41b380291955006e0398032802f1f343d787b90dce1022009c00b094e136c009848f007d004e00984db0012002c69a84a7087a00fc24880608027002426d86650016004c02d87370c821cec3c287730f221b4c05e8786802734d4253803f0922017c628400b8cca136c00484a107f20f94005866700260b0c3cf87a10f461e64545803d0f2d004e333801707ae1324009804d0f1e1e4401e87888027191c39a8ab90236015400d804300261e1a00dc2d30e2e323c3c7802105ae076c00d40178992199c18980590c8e1cf436e8735157201dc1eb801708160164323873d0dba01fc3a788f900a1005e03f801700272dc43c4400b80120fdc1f283f909420f5c33284db0016288c03384c90cce031c51186470e7a1cec39a87010dca2ae4023804d0f1e01c4167867516260b5c3b9879115aa22d412085e3172211dc67385771646004a026c40b0f961f34017804c808f011c3c94071859e01c459e4047808e1e1a005c00907ca12841eb866509b60c4c00580870992199c03a86470e7a1b7403f87890c8e1cf436e840b193e23e43ae802f0eb101fe3ad88f90f7901d603b86470e7a1b7400b80478f222a2c3c440178f6223e43aa400b80120f941fc84a10cca136c12883d7010a305c00b82b9008e35045e6866717d2085c1788801175e06cc3c887890bbe002a00bc01708161a5412884c9059a2fa465e80f10bae01fc03a8862810b021402387910f120b2c5458754810b021410840778f7e191c03b875e810b005c1668be900ba1a543068b3115a6098c17e82f1102e0ec445285110a0a24344318963081e081c671407780ae2c641ba4075901a205c486818d0501005e16680170e2d00a6525831b0052105a039c36714b901be5258d5918a10186398805f804a105a02ec2cd1799016e69a82cd04a22fa4108860d04fe2854282826305e22fd429540519036204c017805080b30b2c16187508013199c00440558f721f343df83c10bbe2954658404785961d7a017c5df0c821cec372873d0e02342c385842d103a2d8c0c683a5008d002e1b08641196216fc39e40098f1e002c004802e80a3327c40c402f89421e22004c00b0cc2199401787910f260f0c26d8009007b327c2ef86410e7a1b741b085f90e6a2ae4589857b15b21cec37287010f1a1e0c685870b085a20745b18111057e34e41d280f70a11006e3c181ff0ec500262fc85df0c821cd455c8b1305ae136c250800900a2304c01e81c5170a0adc17c801b00aa046201ec3c3007901562c9899e8037029c056801a807b177c320873d0e021aa464f803c80a317342e980d9132d00f601e88e11039013664f87c6808f03dc140402f805e1e4c5458786805f1f3434e87b6801302c416680091aad002e005878e801f15e428a400b8016003c67484a7005e2edc3c9402f8016003c33280b90cc21f343dc87af053e1022005c665001e136c67484a700160f2c21f843d0c160c743c885df0c821cf438784e30f19002e332800b001e136c3f584a7005a029c6288ce5092200946268417063a00bc2ef86410e7a1cd43878ab909c62c4c16b8041198e15a42c9858b175e0152020c047191100be2f987eb19d202e43db87ad0bca0ef4204873b0e6a1b4c55c83dd0e32103c23c850d0eba371c13a82cb10ed00b605c803f005a1cec36987910f0e294c3c2402d8c8e0144320400f801e1e3a00fc7170c5e11b417b86110bdd003e00786610f25003e00584db0cca132400786490af6129c063802f005a010400f8bef0e9e1a5416586470e6a2ae4325879100b2102c1a1847f05ee0be41e6807f096a1bfc36286730d3204f44ff401f8be60f2c343801f00b6127c02e8bff191e05ac0dd82330ace0bc44a7821c8083192406384a70796010439a873f15721a5c58982d700ba043c02f83fd05aa1a5402c804c80bf1644119805f028e011c08b80ad0b8e332a02fcc8f189a056c0138d9280bb007c02d849f191e08cc2b38c0c805b00bc00784a7007e12440388695022604541718be9081615ec1a1863d08fe010439e870100ba00b40118bac805b01c417b83cd005901763058689065e1fe2016c2f90af619240638be900821cd455c864b0e7a1c3c33582e3096a2d1c2c986ff0abe07ec1c9831d005901363c087ad1b8e04da017c649018e01bc253800f007e01a42538649018e0f2c020873d0e6a2ae458982d7005e017418e8c9f0099)) (q (ReplayFast.packedGroup 6 0x1b24164847f0c9200b405e806c80c70d9c05d400b8ee61e2c5f3873515720b245a5800b038a02d459280398f0e006e63e878c80171dcc3c58be70e6a2ae45a5873d0e021aac35482c90bce02fc2bd8b25196a208c2dc80b90182006c3fb81d5044e1be40da83a7007205640ab853b0e222d943518063001503063ac8c7d0ea902fe05f877317ce1cd455c8b4b0172160432585f9011e1e4205fc7730f162f9c39a8ab91b4e16043b140bd8046360205dc08b168d02e66b4876c816b022c56140b1849e0af4150407b8b2a01ea029c0530f1d009e013878e806b00d43c7402180421e3a003c0070f1d02be6b3878e80f301e43c7400380061e3a056c54b0f1d02ae361878e813302643c740a9904e1e3a053c8550f1d028e2a3878e813f37443c7409d983a1e3a04dcba90f1d024631b878e811f198c3c7408d8b561e3a045c5730f1d021e1d9878e810b199c3c74023854e008a03fc5df0f2101ee22e85ed149a1cca011c2590c0a0f2c25f86cf15ae033c0114015859e0052036c79300d72c943c3401980da0062023c2c10e8d00f631f85f304a2011c01e802c80d32d2c3a2866b17cd01966af8b090c8d016e258878680a72fbc23c816f0bba152418b81c101221402027c32b0d9d01060dc82d90b022d4200fc66b0c8d007600f801c807731ec40582b3056215a40e582590845007e03d8b27066212ec00f40379572154c33c402d8f2600dc3c487910bbe190439a8ab918ee1cec37286d300761e1c258878b15961e1405e8a530de200b43b9403b807618d201bc7910bbe190439a8ab918ee12ac668873b0dca1ba43698789006e31f43c1878d0586014c007803f8b261d8a01bc3670956031c3c8878709621e2c5658785019a02f4529848708960ef437885930ee602e429c8cf3083a0c7456d8393191e01ac03f80370276010200cc365003100ee0258acc806312c43db401d89760072015c2c5026d0076198801d185e10f4645804c804f197c013866304a22fa42d085ab00560bd417f8bb515fa2fb45e682790396137c04d848304c61834196852a8057199c32f8027009e00ec252802b1976197c0278667004e00ec2d385a1006200fc248861e80632fa4128802b04f2098c32f80270cc6171429e805c8057197c0278667004e00ec2d385ab04a236b4178828f15fa2fb466084a5044212a403282ab04fd00a6148828f0061009e1288027056a00a4027863f0e6200aa013c5af0cce06fc2088027055a2b24252874a804f00a401383b50ac602142d5808700d20d4c02d40878be609bc2854085956632ea013c029004e36346334065862e104a014c2910cc6013c128863f179a09e407c80c50202030401481490057209c032837880530ebc2d385ab0b4200ac5968029082634d4001843c809f0d64128804f142a042c13f81a900b5013e1ac8105009e016e1d98030809f094408286630be618fc027856f03960724042805b01860fcc514408586b210ac62e404f84a20ad4053863f051e09e44138161009e2c7c08c403d878630f2004c6d30e761902003c6670f160c0433186670006090c00482f9000e16bc12488b70dfa04143658b5f011e0772004c0090cce1292004c3010cc600f411d80090116168c2d78cc680131c3404680850602334c004878b0cc600f412180870b5e0be42564085810a0c04331803d00961e2c04e85af0602198c01e824305f20bcc5f68059095902761f780e3160231c2042cdc30602311c004878b0602311c00480a70cc600f411d824305f20bf42d185ad0b5216bc2568289010e02741288279010a12a204ec28902a2047c2b8403d807a000a04dc1491ada00641aa80a71aad02563af875709661d52049c7450cd62f82038c5d900e1023e2f8808e80eb08dc03a407f89ca01fa048c575047d023e18c854b18c100965dd8ad517d60092029c5f905b20bbc6054037806e014c17d885f077204ac4374053925e223405c80530266217c17d8036811b0be41808716810b17cc63081691b9502066d0840080ff13b4004407b8976007464f402d850600b2019c0330ef101de257878a80eb0b8c0e2817a80e32ccc1e8841b0b8a098200ec4bb06620072030c07b13e601f4451404b89b613ac27784e7009900360068787098a012a006c04b0cba1e442ef86410e7e19b439a8b350e761b9437485fd095612f4261878b0f121ca42268481169a3364299853709aa028c1b18dbb0019012e2c7804b0f1a003c030404b8096018632e8790809701843b1847d05ae012c3c485df05ca1c0c3c140618c0e2f0a007c5df0c821cec372873d0e021c3c27c85790a661c2c68585fb103a2d8c00780610b3203dc1af84530aba1a8c102814502e9012e32e83670986163c3c885df0c821cec36986e500ee01d40258cab15921e142ec85d10f0e1bc405e8a5300e2196a03bc791181202ec24c8b570f0e17643c286f1017a294c038c2830ee602e40384075821e1e442ef86410e761b9439e870f0986123c03a860918fa10ec3c640758f22177c320873d0e021c3c1b384c30b1e1e1c2fe800f0f1a11f416b82e505ce1e0c5a48762801f15e4299800f194e1662038c2ed14290176306821080432b2408a811306ce12fc31e85850ae615c45a3822103920cac010808d0101009605980bf022d007600e874106ba2c9c0d3802519f603fc018805d072a) (q (ReplayFast.packedGroup 6 0x433287910bf2177c0018acb000e15ec264874300220d8432084ab0e7a1cec36e87010dca00145d285310a7214dc2f8800900160134223846908d6185c00683a50b2e003c41c89f10aba08e411e8769036a0252007c5df000213246dd869a801b286c4a2859c8017000c00086650f22177c320873d0dba2b2c1cf821916d60c4c69680570129002622c8b9d00260132002c00307ae000426480070cca1e442ef8743005e0c0427a82fb000a00743c64005800e004400087910bbe1d0c0018acb07ae13240048531000a0b24165803317de1d52004c5df0c821cf439d86e50e021d0c2fc8da517ee010c1d08044800700040428793000600b43c280030f2217e460783bf17c212ac39e8701001217e45f0873515722c4c39e87010e1e145c40e800f040e00fa004c57b00021e1c3c6806f0039001e042800080071994000c0010f2635ac006879300031e2c32480010be6002c00a82990006001c2f28b0d002e1e1c1268c7d15921e340878b2b008e033463f874e800f00541618003002a002c23f80010f161924003802d0f0a01ec2988c950e7a1c043f640078f1601ac001c015001600043c580030032001c14c87850f0e01643a785e5096211245d983bd18222ee40db8bb100120f6c26986810e7a0cfc04180ed025a1aa40eb8b9b03b1001e3c580010006001a00cc785053217cc324808b000e01643a78c11036e1cec39a86d30dca2b6404780c70f2217842e18c32800f1e142f2864917de028c29880c70f221cac3974003800e005400580010be61e2c001808f0f22177c00c808b053201643a781b70c861cf439a873f15721a5c04e8ac90f1a043c5a5805719ea0dda00cc2d300a5000e04780150002002c161808b078a0a6432486470e761cd439f86e5157219b400c801b0186000c1fc88f50d06012403c40038002031400a82c30f16022c2f98b6d0a1e02b413a801f011a000c256401b80021e2c00a82c30c8e1cec37287351572006439f866d0be6020418c801b02721e1c25880b709a9007e09c800700161e2c04480970136007c25580aa803f2d2c26a87c5089a1eca00dc0010be6002c040878b002a0b0c32387350082001c001801b06ce021c04c80ae8037001c12d863300520f3402d806110d6039c33f40198fd6022c00580010be61e2c2238cb700062f241f58b6d013e14c4309803116961f1200ac78b0002002c00c878300360b34324808f0042005200dc47f0c9200f403682cb05a21d3a00cc783001600042f9878b04a21e1400b802117d21d8c2f98251002e023c3c885810f0e024c6d3401788fe19240168b0d00a21e1a00ac027000e2fa404d805d0bae01c40b486548017005400580010f161e2403b801f0c8e1d1439a864f166a0b5c2da810f1aae1e0a00ac789001601943c5400b85861e0c0008be90016017c131813f014a09443c480770526183c15c8649011e19bc0878d57190a0ad417981cb002e131c2528a49132a29ac53b818d01d20284692400b8f1200043c5807700161924063807f17e6043c6ab82d71801002e00a8649018e352c15c879500b2001c029400180321e2400587830ee6093c3c5800b0036019c01180250bce191439a8ad915720d9c63e87870c0212c46d380370aae0eec058810f093e023c00040258c920092011c78b00ce006c3248023004b31f40364023803631f43c3808f0f161dcc011824f0bce019c322873515b22ae46d385570542043c000803480471dcc2f3878b00ce191439a8ab90c7a006c288800b00460d9c63e80910f2e1d942c08da680471cf43808b250fda1e5c2988ce08037002c00d83fd0f1a1dcc2f386490c8a1cd455c8b29019a1e2c3c687730bce002c00d83fd0c8a1cd455c8b4b004612ac2bf8da70bfe13e401287970eaa093c34680470776356a012c78b0ee6002c3c6801b07fa179c322873515722d2c011802b06ce18f459482d709561cf438780190c922b2401c8073004a181401680a88073164c2ff857f0c920c74194851902e6086c111800705f20c0411c83830c6a119c256402b86ce179c322873515722d2c2558ad90366070c0e3871b021e02c43c14025879631ac650402380321e2200dc0190f121e343b980690f1a17fc27c800b0ee61e2c25584b106ce006c564849f0f2e0eec346401b821e1e2c1b384b1095618f43c6800b0ee619245f3873d0e6a1c0455c8b2900361e5c5668025004612a2012c0910199008e1d187ed085a14c43c88d8108ba207c059805480371dcc5f3873515b22ae439d873d00161dd41b3863d0bfe13e42f3824f18920a8439281b30ab6029c255878b06ce0eec24c81cf09520f5c38086dd0afe0e8c69087ed06e60dc40cd853500fa0c1c368831480270e7c00940198f161dcc00582c900ca1e0a00ac8230f21002e00587890ee61e2c5f3873515722cd42f380770aaa16d43278b4b021e0b5c63d863f0f0e1e3461787410076071403a82f9056e368c12c801909fa310a005c7730f162f9c39a8ab9001600543b185811b4e1e1c00d82cf16522d2c16b84ab004a2eec64e804e80171dcc3c58be70e7e1a5c39a8ab90e7a1aa41648649001612ac258806300722ca416b86c9021e008c3b48755130a1d540da82c900ae00ac09a808b0f4a133c2f88376804700841e586c908fe18fc0168605004635fa031c78b0ee6002c03184ab05c6) (ReplayFast.packedGroup 0 0x219843c98001009600040038665005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20525 : (runProg 6 (evenMask 217) (s20525,get4 s20525 0) p20525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h27 h46 h62 h64 h78 h79 h91 h96 h102 h103 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u2 := (R (R (R (R Z4061 u15 15) u27 27) u79 79) u91 91)
  have u66 := (R (R (R (R Z4062 u15 15) u27 27) u79 79) u91 91)
  have u3 := (R (R (R (R Z4063 u15 15) u27 27) u79 79) u91 91)
  have u67 := (R (R (R (R Z4064 u15 15) u27 27) u79 79) u91 91)
  have u14 := (R (R (R (R (R Z4736 u15 15) u27 27) u78 78) u79 79) u91 91)
  have u38 := (R (R (R (R (R Z4954 u15 15) u27 27) u79 79) u91 91) u102 102)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u54 := (R u62 (R u53 (R u38 Z2761 38) 53) 62)
  have good : Claims4 f s20525 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5303,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1128,Z7444,Z1128,Z1128⟩,Z2184,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z351 4),Z6768,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1340,(R Z7744 u46 46),Z1340,Z1340⟩,(R (R Z2316 u46 46) u61 61),Z3388⟩,⟨⟨(R u68 Z583 68),Z6975,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u128 (R u96 Z1652 96) 128),(R u114 Z2600 114),Z3756⟩,⟨⟨(R Z966 u67 67),Z7197,(R Z966 u67 67),(R Z966 u67 67)⟩,(R u103 Z2009 103),(R u53 Z2821 53),(R (R Z4949 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5507 u27 27) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1180,(R Z7484 u46 46),Z1180,Z1180⟩,Z2217,Z3087⟩,⟨⟨(R u1 Z398 1),(R Z6789 u46 46),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u61 61),Z7806,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2375,Z3493⟩,⟨⟨(R u14 Z653 14),Z7056,(R u14 Z653 14),(R u14 Z653 14)⟩,(R (R Z1788 u3 3) u39 39),Z2648,Z3830⟩,⟨⟨(R u68 Z999 68),Z7300,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u38 Z2042 38),(R u128 Z2893 128),(R (R Z4976 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6480 u46 46),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1222 96),(R Z7593 u46 46),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2239,(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z469,Z6842,Z469,Z469⟩,(R u62 Z1509 62),Z2439,Z3589⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z7077,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,(R u4 Z1833 4),(R u114 Z2694 114),Z3880⟩,⟨⟨(R u117 Z1059 117),(R Z7349 u46 46),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u57 Z2095 57),(R u57 Z2927 57),(R (R Z5039 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u78 78) u102 102),Z6735,(R (R (R Z280 u66 66) u78 78) u102 102),(R (R (R Z280 u66 66) u78 78) u102 102)⟩,⟨Z1304,Z7660,Z1304,Z1304⟩,Z2273,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),(R Z6897 u46 46),(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,(R (R (R Z1578 u15 15) u27 27) u32 32),(R u128 Z2486 128),Z3692⟩,⟨⟨Z892,(R Z7133 u46 46),Z892,Z892⟩,(R u53 (R u38 Z1879 38) 53),(R u117 Z2740 117),(R (R Z4921 u15 15) u79 79)⟩,⟨⟨Z1108,Z7412,Z1108,Z1108⟩,Z2164,(R u57 Z2949 57),Z5111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5336,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1135,Z7450,Z1135,Z1135⟩,Z2188,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z365 68),Z6773,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1418 u27 27),(R Z7759 u46 46),(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2322,Z3418⟩,⟨⟨(R u68 Z590 68),(R Z7005 u46 46),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u65 Z1689 65),(R u114 (R Z2607 u113 113) 114),Z3763⟩,⟨⟨Z970,(R Z7244 u46 46),Z970,Z970⟩,(R u103 Z2014 103),(R u117 Z2843 117),(R (R (R (R Z4958 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5757,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1195,(R Z7518 u46 46),Z1195,Z1195⟩,Z2222,(R u128 Z3091 128)⟩,⟨⟨(R u65 Z421 65),Z6809,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1481,Z7835,Z1481,Z1481⟩,(R (R (R Z2400 u78 78) u102 102) u126 126),Z3531⟩,⟨⟨(R u14 Z658 14),Z7061,(R u14 Z658 14),(R u14 Z658 14)⟩,(R u103 Z1796 103),(R Z2661 u113 113),Z3854⟩,⟨⟨(R u68 Z1010 68),Z7305,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2055 u39 39),(R u128 Z2900 128),(R (R Z5016 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z6696 u46 46),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),(R Z7627 u46 46),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2243,Z3211⟩,⟨⟨(R (R Z488 u66 66) u78 78),Z6846,(R (R Z488 u66 66) u78 78),(R (R Z488 u66 66) u78 78)⟩,(R u62 (R u14 Z1519 14) 62),Z2454,Z3613⟩,⟨⟨(R u65 Z843 65),Z7097,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u4 Z1838 4),(R u114 Z2704 114),Z3885⟩,⟨⟨(R u117 Z1067 117),Z7357,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u121 Z2119 121),(R u121 Z2931 121),(R (R Z5051 u15 15) u79 79)⟩⟩,⟨⟨⟨Z310,Z6739,Z310,Z310⟩,⟨Z1320,(R Z7678 u46 46),Z1320,Z1320⟩,Z2279,(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨(R u4 Z554 4),Z6922,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1594,Z2493,Z3719⟩,⟨⟨(R u114 Z899 114),(R Z7148 u46 46),(R u114 Z899 114),(R u114 Z899 114)⟩,(R u117 (R u103 Z1913 103) 117),(R u117 Z2745 117),(R (R Z4928 u15 15) u79 79)⟩,⟨⟨Z1115,Z7424,Z1115,Z1115⟩,Z2171,(R u57 Z2956 57),Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5430 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,Z7462,Z1158,Z1158⟩,Z2198,Z3072⟩,⟨⟨(R u68 Z372 68),Z6780,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1432 96),Z7780,(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2330,Z3427⟩,⟨⟨(R u14 Z609 14),(R Z7023 u46 46),(R u14 Z609 14),(R u14 Z609 14)⟩,(R Z1706 u113 113),Z2613,Z3793⟩,⟨⟨(R u4 Z980 4),(R Z7279 u46 46),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u103 Z2023 103),(R u117 Z2847 117),(R (R (R (R Z4963 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z6156 u46 46),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R Z1208 u32 32),(R Z7562 u46 46),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2226,(R u128 Z3095 128)⟩,⟨⟨(R u65 Z428 65),Z6823,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1496,(R Z7844 u46 46),Z1496,Z1496⟩,Z2407,Z3548⟩,⟨⟨(R u14 Z666 14),Z7066,(R u14 Z666 14),(R u14 Z666 14)⟩,(R u103 Z1808 103),Z2666,Z3866⟩,⟨⟨Z1018,Z7327,Z1018,Z1018⟩,(R u103 Z2065 103),Z2908,(R (R Z5021 u15 15) u79 79)⟩⟩,⟨⟨⟨Z225,Z6719,Z225,Z225⟩,⟨(R u121 Z1268 121),Z7644,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2259,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R Z6874 u46 46),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,Z1531,Z2472,Z3639⟩,⟨⟨(R u65 Z854 65),Z7115,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u68 Z1854 68),Z2717,(R (R Z4907 u15 15) u79 79)⟩,⟨⟨Z1088,(R Z7366 u46 46),Z1088,Z1088⟩,(R u121 Z2126 121),(R u121 Z2937 121),(R (R Z5058 u27 27) u91 91)⟩⟩,⟨⟨⟨Z334,Z6745,Z334,Z334⟩,⟨Z1329,(R Z7708 u46 46),Z1329,Z1329⟩,Z2287,Z3351⟩,⟨⟨(R u4 Z561 4),Z6934,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u128 (R u96 Z1639 96) 128),(R u128 Z2497 128),Z3729⟩,⟨⟨(R Z911 u66 66),(R Z7168 u46 46),(R Z911 u66 66),(R Z911 u66 66)⟩,(R (R (R u38 Z1945 38) u46 46) u54 54),(R u117 (R Z2752 u113 113) 117),(R (R Z4934 u15 15) u79 79)⟩,⟨⟨Z1120,(R Z7430 u46 46),Z1120,Z1120⟩,Z2176,(R u121 (R u114 Z2980 114) 121),(R (R Z5214 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5483 u27 27) u91 91),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1176,Z7474,Z1176,Z1176⟩,Z2210,(R u128 Z3083 128)⟩,⟨⟨(R u68 Z379 68),Z6784,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1447,Z7797,Z1447,Z1447⟩,Z2342,Z3469⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z7043,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,(R u114 Z1752 114),Z2639,Z3806⟩,⟨⟨(R u4 Z987 4),Z7295,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u103 Z2027 103),(R (R Z2880 u54 54) u64 64),(R (R Z4971 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z6333 u46 46),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 Z1216 96),Z7576,(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2234,Z3102⟩,⟨⟨Z440,Z6829,Z440,Z440⟩,Z1500,(R u103 Z2429 103),Z3582⟩,⟨⟨Z758,Z7072,Z758,Z758⟩,(R u4 Z1825 4),Z2684,Z3875⟩,⟨⟨(R u53 Z1038 53),Z7337,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2082 u102 102),(R u57 Z2920 57),(R (R Z5028 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z6725,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R u121 Z1280 121),(R Z7648 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2269,(R u128 Z3247 128)⟩,⟨⟨Z523,Z6887,Z523,Z523⟩,Z1568,Z2481,Z3647⟩,⟨⟨Z875,Z7125,Z875,Z875⟩,(R u68 Z1862 68),(R u53 Z2731 53),(R (R Z4916 u15 15) u79 79)⟩,⟨⟨(R Z1101 u54 54),(R Z7392 u46 46),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2151,(R u121 Z2944 121),Z5079⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z6760 u46 46),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1336,(R Z7728 u46 46),Z1336,Z1336⟩,Z2292,Z3359⟩,⟨⟨(R u68 Z574 68),Z6952,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u128 (R u96 Z1647 96) 128),(R u57 (R u53 Z2518 53) 57),Z3735⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z7190,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,(R u103 Z2004 103),(R u53 Z2807 53),(R (R Z4944 u15 15) u79 79)⟩,⟨⟨Z1124,Z7439,Z1124,Z1124⟩,Z2180,(R u57 Z3000 57),Z5232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5322 u27 27) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1129,Z7447,Z1129,Z1129⟩,Z2185,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z352 4),Z6769,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,Z7754,Z1394,Z1394⟩,(R (R Z2318 u46 46) u61 61),Z3412⟩,⟨⟨(R u68 Z586 68),Z6976,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u96 Z1653 96),(R u114 Z2601 114),Z3758⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z7198 u46 46),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,(R u103 Z2010 103),(R u117 Z2833 117),(R (R (R (R Z4952 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5548,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1181,Z7502,Z1181,Z1181⟩,Z2219,Z3088⟩,⟨⟨(R u1 Z404 1),Z6790,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1476,Z7810,Z1476,Z1476⟩,(R (R Z2397 u78 78) u126 126),Z3498⟩,⟨⟨(R u14 Z654 14),Z7057,(R u14 Z654 14),(R u14 Z654 14)⟩,(R Z1789 u3 3),Z2649,Z3833⟩,⟨⟨(R u68 Z1002 68),Z7301,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u38 Z2044 38),(R u128 Z2894 128),(R (R Z4978 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6520 u46 46),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1223 96),(R Z7601 u46 46),(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2240,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z476,Z6843,Z476,Z476⟩,(R u62 (R u14 Z1510 14) 62),(R u103 Z2441 103),Z3591⟩,⟨⟨(R u1 Z814 1),(R Z7078 u46 46),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u4 Z1834 4),(R u114 Z2696 114),Z3881⟩,⟨⟨(R u117 Z1062 117),Z7353,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u121 Z2112 121),(R u57 Z2928 57),(R (R Z5041 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z303 u3 3) u15 15) u39 39),Z6736,(R (R (R Z303 u3 3) u15 15) u39 39),(R (R (R Z303 u3 3) u15 15) u39 39)⟩,⟨Z1316,Z7665,Z1316,Z1316⟩,Z2275,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨Z546,Z6905,Z546,Z546⟩,(R u96 Z1581 96),Z2487,Z3696⟩,⟨⟨(R u114 Z894 114),Z7134,(R u114 Z894 114),(R u114 Z894 114)⟩,(R u53 Z1888 53),(R u117 Z2741 117),(R (R (R (R Z4922 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨Z1110,Z7413,Z1110,Z1110⟩,Z2166,(R u57 Z2950 57),Z5189⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5379,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1137,Z7451,Z1137,Z1137⟩,Z2189,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z366 68),Z6774,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z7760,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2323,Z3422⟩,⟨⟨(R u68 Z592 68),Z7009,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u65 Z1692 65),(R u114 (R Z2608 u113 113) 114),Z3784⟩,⟨⟨(R u4 Z973 4),(R Z7253 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u103 Z2018 103),(R u117 (R u103 Z2844 103) 117),(R (R (R (R Z4959 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5785,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1198,(R Z7527 u46 46),Z1198,Z1198⟩,Z2223,Z3092⟩,⟨⟨(R u65 Z422 65),Z6813,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,(R Z7837 u46 46),Z1485,Z1485⟩,Z2401,Z3540⟩,⟨⟨(R u14 Z660 14),Z7062,(R u14 Z660 14),(R u14 Z660 14)⟩,(R u103 Z1802 103),(R Z2662 u113 113),Z3859⟩,⟨⟨(R u68 Z1012 68),(R Z7316 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u103 Z2061 103),(R u128 Z2902 128),(R (R Z5017 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6716,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1231,Z7633,Z1231,Z1231⟩,Z2245,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z491 u66 66) u78 78),(R Z6852 u46 46),(R (R Z491 u66 66) u78 78),(R (R Z491 u66 66) u78 78)⟩,(R u62 (R u14 Z1520 14) 62),Z2459,Z3632⟩,⟨⟨(R u65 Z845 65),Z7098,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u68 Z1848 68),(R u114 Z2705 114),(R (R Z4904 u15 15) u79 79)⟩,⟨⟨(R u117 Z1069 117),(R Z7358 u46 46),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u121 Z2121 121),(R u121 Z2933 121),(R (R Z5053 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u103 Z317 103),Z6742,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1322,(R Z7682 u46 46),Z1322,Z1322⟩,Z2281,Z3331⟩,⟨⟨(R u4 Z555 4),Z6923,(R u4 Z555 4),(R u4 Z555 4)⟩,(R (R Z1605 u79 79) u91 91),(R u128 Z2494 128),Z3725⟩,⟨⟨Z901,(R Z7154 u46 46),Z901,Z901⟩,(R u117 Z1914 117),(R u117 Z2749 117),(R (R Z4930 u15 15) u79 79)⟩,⟨⟨Z1116,Z7427,Z1116,Z1116⟩,Z2173,(R u121 (R u114 Z2974 114) 121),Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5473 u27 27) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1165,Z7463,Z1165,Z1165⟩,Z2204,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z373 68),Z6781,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1433 96),(R Z7783 u46 46),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2332,Z3428⟩,⟨⟨Z644,(R Z7027 u46 46),Z644,Z644⟩,Z1712,Z2623,Z3794⟩,⟨⟨(R u4 Z982 4),(R Z7283 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u103 Z2024 103),(R u117 (R u103 Z2848 103) 117),(R (R (R (R Z4965 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨Z175,(R Z6220 u46 46),Z175,Z175⟩,⟨(R u96 Z1210 96),Z7567,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2228,(R u128 Z3096 128)⟩,⟨⟨(R u65 Z430 65),Z6824,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1497,Z2413,Z3550⟩,⟨⟨(R u14 Z669 14),Z7069,(R u14 Z669 14),(R u14 Z669 14)⟩,(R Z1815 u67 67),Z2671,Z3868⟩,⟨⟨Z1023,(R Z7328 u46 46),Z1023,Z1023⟩,(R u103 Z2066 103),(R u57 Z2914 57),(R (R Z5024 u15 15) u79 79)⟩⟩,⟨⟨⟨Z228,Z6721,Z228,Z228⟩,⟨(R u121 Z1270 121),Z7645,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2264,(R u128 Z3243 128)⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z6878 u46 46),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,(R u96 Z1537 96),(R (R Z2475 u46 46) u64 64),Z3641⟩,⟨⟨(R Z859 u113 113),Z7118,(R Z859 u113 113),(R Z859 u113 113)⟩,(R u68 Z1857 68),(R u53 Z2726 53),(R (R Z4911 u15 15) u79 79)⟩,⟨⟨Z1090,(R Z7379 u46 46),Z1090,Z1090⟩,(R u121 Z2128 121),(R u121 Z2938 121),Z5059⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6746,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1330,(R Z7719 u46 46),Z1330,Z1330⟩,Z2289,Z3353⟩,⟨⟨(R u4 Z563 4),Z6936,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u128 (R u96 Z1641 96) 128),(R u128 Z2499 128),Z3730⟩,⟨⟨Z917,Z7173,Z917,Z917⟩,(R (R (R u38 Z1948 38) u46 46) u54 54),(R u117 (R u114 Z2780 114) 117),(R (R (R (R Z4937 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨Z1121,Z7431,Z1121,Z1121⟩,Z2177,(R u121 (R u114 Z2981 114) 121),(R (R Z5215 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5485 u27 27) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1177,(R Z7475 u46 46),Z1177,Z1177⟩,Z2212,(R u128 Z3084 128)⟩,⟨⟨Z384,Z6786,Z384,Z384⟩,⟨(R Z1469 u61 61),Z7798,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2344,Z3471⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z7049 u46 46),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,(R (R Z1760 u66 66) u102 102),Z2644,Z3823⟩,⟨⟨(R u4 Z989 4),Z7296,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u103 Z2028 103),(R (R Z2881 u54 54) u64 64),(R (R Z4972 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z6336 u46 46),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 Z1217 96),Z7582,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2236,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u14 Z453 14),(R Z6835 u46 46),(R u14 Z453 14),(R u14 Z453 14)⟩,(R u14 Z1506 14),(R u103 Z2432 103),Z3583⟩,⟨⟨(R u14 Z773 14),Z7073,(R u14 Z773 14),(R u14 Z773 14)⟩,(R u4 Z1827 4),(R Z2690 u50 50),Z3876⟩,⟨⟨(R u117 Z1053 117),Z7338,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2083,(R u57 Z2921 57),(R (R Z5029 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z276 u66 66) u78 78) u102 102),(R Z6727 u46 46),(R (R (R Z276 u66 66) u78 78) u102 102),(R (R (R Z276 u66 66) u78 78) u102 102)⟩,⟨Z1288,Z7649,Z1288,Z1288⟩,Z2270,Z3263⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z6888,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,(R (R (R Z1574 u15 15) u27 27) u32 32),(R u128 Z2483 128),Z3651⟩,⟨⟨(R Z885 u2 2),Z7128,(R Z885 u2 2),(R Z885 u2 2)⟩,(R u68 Z1863 68),(R u53 Z2735 53),(R (R Z4917 u15 15) u79 79)⟩,⟨⟨(R Z1102 u54 54),(R Z7393 u46 46),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R Z2157 u46 46),(R u121 (R Z2945 u113 113) 121),Z5081⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6764,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1337,(R Z7737 u46 46),Z1337,Z1337⟩,Z2293,Z3382⟩,⟨⟨(R u68 Z577 68),(R Z6967 u46 46),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u128 (R u96 Z1648 96) 128),(R u114 Z2597 114),Z3739⟩,⟨⟨Z950,Z7191,Z950,Z950⟩,(R u103 Z2005 103),(R u53 Z2808 53),(R (R Z4945 u15 15) u79 79)⟩,⟨⟨Z1125,(R Z7440 u46 46),Z1125,Z1125⟩,Z2181,(R u57 Z3001 57),Z5268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5326 u27 27) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1130,Z7448,Z1130,Z1130⟩,Z2186,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z353 4),Z6770,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1409,(R Z7755 u46 46),Z1409,Z1409⟩,(R (R Z2319 u46 46) u61 61),Z3413⟩,⟨⟨(R u68 Z587 68),(R Z6978 u46 46),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u1 Z1663 1),(R u114 Z2602 114),Z3759⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z7228,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,(R u103 Z2011 103),(R u117 (R u103 Z2835 103) 117),(R (R (R (R Z4956 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5571,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R Z7508 u46 46),Z1182,Z1182⟩,Z2220,(R u128 Z3089 128)⟩,⟨⟨(R u65 Z415 65),Z6791,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1478,(R Z7823 u46 46),Z1478,Z1478⟩,(R (R (R Z2398 u78 78) u102 102) u126 126),Z3501⟩,⟨⟨(R u14 Z655 14),Z7058,(R u14 Z655 14),(R u14 Z655 14)⟩,(R (R Z1790 u3 3) u39 39),Z2659,Z3837⟩,⟨⟨(R u68 Z1004 68),Z7302,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u38 Z2046 38),(R u128 Z2896 128),(R (R Z5012 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z6556 u46 46),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1224,(R Z7619 u46 46),Z1224,Z1224⟩,Z2241,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z482,(R Z6844 u46 46),Z482,Z482⟩,(R u14 Z1517 14),(R u103 Z2444 103),Z3606⟩,⟨⟨(R u1 Z823 1),Z7079,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u4 Z1836 4),Z2699,Z3882⟩,⟨⟨(R u117 Z1064 117),Z7354,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u121 Z2115 121),(R (R u57 Z2929 57) u61 61),(R (R Z5048 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z304 u3 3) u39 39),Z6737,(R (R Z304 u3 3) u39 39),(R (R Z304 u3 3) u39 39)⟩,⟨Z1317,Z7671,Z1317,Z1317⟩,Z2276,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u4 Z548 4),Z6917,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u96 Z1583 96),Z2491,Z3710⟩,⟨⟨Z895,Z7135,Z895,Z895⟩,(R u117 (R u103 Z1909 103) 117),(R u117 Z2743 117),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨Z1113,(R Z7419 u46 46),Z1113,Z1113⟩,Z2167,(R u62 (R u57 Z2952 57) 62),(R (R Z5193 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5424 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,(R Z7457 u46 46),Z1146,Z1146⟩,Z2194,(R Z3050 u91 91)⟩,⟨⟨(R u68 Z367 68),(R Z6775 u46 46),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1420 u32 32),(R Z7763 u46 46),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2325,Z3424⟩,⟨⟨Z595,Z7014,Z595,Z595⟩,(R u65 Z1694 65),(R u114 (R Z2610 u113 113) 114),Z3787⟩,⟨⟨(R u4 Z976 4),(R Z7261 u46 46),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u103 Z2020 103),(R u117 Z2845 117),(R (R (R (R Z4961 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6016 u46 46),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R Z7542 u46 46),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2224,Z3093⟩,⟨⟨(R u65 Z424 65),Z6818,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R Z7838 u46 46),Z1487,Z1487⟩,Z2402,Z3545⟩,⟨⟨(R u14 Z663 14),Z7063,(R u14 Z663 14),(R u14 Z663 14)⟩,(R u103 Z1803 103),(R Z2663 u113 113),Z3860⟩,⟨⟨(R u68 Z1015 68),Z7322,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u103 Z2062 103),(R u128 Z2903 128),(R (R Z5018 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6717,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R Z7639 u46 46),Z1235,Z1235⟩,Z2248,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z492 u66 66) u78 78),(R Z6865 u46 46),(R (R Z492 u66 66) u78 78),(R (R Z492 u66 66) u78 78)⟩,(R u96 Z1527 96),Z2461,Z3633⟩,⟨⟨(R u65 Z849 65),Z7108,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u68 Z1851 68),(R u114 Z2706 114),(R (R Z4905 u15 15) u79 79)⟩,⟨⟨Z1070,Z7360,Z1070,Z1070⟩,(R u121 Z2123 121),(R u121 Z2934 121),(R (R Z5055 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u103 Z323 103),Z6743,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1326,(R Z7693 u46 46),Z1326,Z1326⟩,Z2282,Z3337⟩,⟨⟨(R u4 Z557 4),(R Z6928 u46 46),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u128 (R u96 Z1636 96) 128),Z2495,Z3726⟩,⟨⟨(R u114 Z903 114),(R Z7159 u46 46),(R u114 Z903 114),(R u114 Z903 114)⟩,(R u117 Z1917 117),(R u117 Z2750 117),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨Z1118,Z7428,Z1118,Z1118⟩,Z2174,(R u121 Z2975 121),Z5205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5478 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1166,Z7468,Z1166,Z1166⟩,Z2207,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z377 68),Z6782,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1438 96),(R Z7787 u46 46),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2334,Z3430⟩,⟨⟨Z645,Z7038,Z645,Z645⟩,(R (R Z1736 u2 2) u50 50),Z2634,Z3795⟩,⟨⟨(R u4 Z984 4),(R Z7287 u46 46),(R u4 Z984 4),(R u4 Z984 4)⟩,(R u103 Z2025 103),Z2859,(R (R Z4969 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6256,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1212,Z7568,Z1212,Z1212⟩,Z2232,(R u128 Z3097 128)⟩,⟨⟨(R u65 Z431 65),(R Z6825 u46 46),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1498,(R (R Z2423 u15 15) u39 39),Z3551⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z7070,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,Z1818,Z2672,Z3873⟩,⟨⟨(R u53 Z1027 53),Z7332,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2073,(R u57 Z2917 57),(R (R Z5025 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u14 Z242 14),Z6722,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u121 Z1271 121),Z7646,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2266,(R u128 Z3244 128)⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R Z6879 u46 46),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,(R (R Z1551 u78 78) u126 126),(R (R Z2477 u46 46) u64 64),Z3642⟩,⟨⟨Z864,Z7123,Z864,Z864⟩,(R u68 Z1859 68),(R u53 Z2728 53),(R (R Z4912 u15 15) u79 79)⟩,⟨⟨(R Z1098 u54 54),(R Z7384 u46 46),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2131,(R u121 Z2940 121),Z5063⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6749,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1331,(R Z7723 u46 46),Z1331,Z1331⟩,Z2290,Z3355⟩,⟨⟨(R u4 Z564 4),Z6940,(R u4 Z564 4),(R u4 Z564 4)⟩,(R u128 (R u96 Z1642 96) 128),(R u128 Z2500 128),Z3732⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z7178,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,(R (R (R u38 Z1949 38) u46 46) u54 54),(R u117 Z2783 117),(R (R Z4938 u15 15) u79 79)⟩,⟨⟨Z1122,Z7432,Z1122,Z1122⟩,Z2178,(R u121 Z2982 121),(R (R Z5219 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5489 u27 27) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1178,(R Z7479 u46 46),Z1178,Z1178⟩,Z2213,(R u128 Z3085 128)⟩,⟨⟨Z387,Z6787,Z387,Z387⟩,⟨(R Z1470 u61 61),(R Z7799 u46 46),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2346,Z3472⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z7053,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,Z1765,Z2645,Z3827⟩,⟨⟨(R u4 Z990 4),Z7297,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u103 Z2029 103),(R (R Z2883 u54 54) u64 64),(R (R Z4974 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6453,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1219 96),Z7583,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2237,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u14 Z459 14),Z6836,(R u14 Z459 14),(R u14 Z459 14)⟩,(R u62 Z1507 62),(R u103 Z2435 103),Z3585⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z7075,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,(R u4 Z1828 4),(R Z2692 u50 50),Z3877⟩,⟨⟨(R u117 Z1056 117),(R Z7339 u46 46),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u57 Z2086 57),(R u57 Z2922 57),(R (R Z5032 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u102 102),Z6732,(R (R Z277 u66 66) u102 102),(R (R Z277 u66 66) u102 102)⟩,⟨Z1300,Z7650,Z1300,Z1300⟩,Z2271,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z6891,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,(R (R (R Z1576 u15 15) u27 27) u32 32),Z2484,Z3675⟩,⟨⟨(R (R Z888 u2 2) u50 50),Z7131,(R (R Z888 u2 2) u50 50),(R (R Z888 u2 2) u50 50)⟩,(R u68 Z1864 68),(R (R (R u53 Z2736 53) u54 54) u61 61),(R (R Z4918 u15 15) u79 79)⟩,⟨⟨Z1103,(R Z7407 u46 46),Z1103,Z1103⟩,(R Z2159 u46 46),Z2946,Z5084⟩⟩,⟨⟨⟨(R u4 Z346 4),Z6766,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1338,Z7742,Z1338,Z1338⟩,Z2294,Z3385⟩,⟨⟨(R u68 Z580 68),Z6971,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u128 (R u96 Z1650 96) 128),(R u114 Z2598 114),Z3750⟩,⟨⟨Z956,Z7192,Z956,Z956⟩,(R u103 Z2007 103),(R u53 Z2810 53),(R (R Z4947 u15 15) u79 79)⟩,⟨⟨Z1126,Z7441,Z1126,Z1126⟩,Z2182,(R u57 Z3002 57),Z5274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1134,(R Z7449 u46 46),Z1134,Z1134⟩,Z2187,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z361 68),Z6772,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z7756,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R (R Z2320 u46 46) u61 61),Z3417⟩,⟨⟨(R u68 Z589 68),(R Z6997 u46 46),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u1 Z1668 1),(R u114 Z2605 114),Z3762⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z7243,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u103 Z2012 103),(R u117 Z2836 117),(R (R (R (R Z4957 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5583,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1186,Z7510,Z1186,Z1186⟩,Z2221,(R u128 Z3090 128)⟩,⟨⟨(R u65 Z418 65),Z6808,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1479,(R Z7833 u46 46),Z1479,Z1479⟩,(R (R (R Z2399 u78 78) u102 102) u126 126),Z3509⟩,⟨⟨(R u14 Z657 14),Z7059,(R u14 Z657 14),(R u14 Z657 14)⟩,(R u103 Z1792 103),(R Z2660 u113 113),Z3840⟩,⟨⟨(R u68 Z1006 68),(R Z7303 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2050,(R u128 Z2899 128),(R (R Z5014 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z6588 u46 46),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1226 96),(R Z7623 u46 46),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2242,(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z6845,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,(R u62 Z1518 62),(R Z2450 u79 79),Z3611⟩,⟨⟨(R u65 Z840 65),Z7080,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u4 Z1837 4),(R u114 Z2703 114),Z3883⟩,⟨⟨(R u117 Z1065 117),Z7356,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u121 Z2117 121),(R u121 Z2930 121),(R (R Z5050 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z306 u3 3) u15 15) u39 39),Z6738,(R (R (R Z306 u3 3) u15 15) u39 39),(R (R (R Z306 u3 3) u15 15) u39 39)⟩,⟨Z1319,(R Z7674 u46 46),Z1319,Z1319⟩,Z2278,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R u4 Z551 4),Z6919,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u96 Z1588 96),(R u128 Z2492 128),Z3713⟩,⟨⟨(R u114 Z897 114),(R Z7141 u46 46),(R u114 Z897 114),(R u114 Z897 114)⟩,(R u117 (R u103 Z1911 103) 117),(R u117 Z2744 117),(R (R Z4927 u15 15) u79 79)⟩,⟨⟨Z1114,Z7423,Z1114,Z1114⟩,Z2169,(R u62 (R u57 Z2953 57) 62),Z5194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5428 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1152,Z7461,Z1152,Z1152⟩,Z2196,Z3052⟩,⟨⟨(R u68 Z371 68),Z6777,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1431 96),(R Z7764 u46 46),(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2328,Z3425⟩,⟨⟨Z599,Z7020,Z599,Z599⟩,(R u65 Z1700 65),(R u114 (R Z2611 u113 113) 114),Z3789⟩,⟨⟨(R u4 Z978 4),(R Z7268 u46 46),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u103 Z2021 103),(R u117 (R u103 Z2846 103) 117),(R (R (R (R Z4962 u15 15) u27 27) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6088 u46 46),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),(R Z7557 u46 46),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2225,Z3094⟩,⟨⟨(R u65 Z427 65),Z6819,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1495,(R Z7843 u46 46),Z1495,Z1495⟩,Z2404,Z3547⟩,⟨⟨(R u14 Z664 14),(R Z7064 u46 46),(R u14 Z664 14),(R u14 Z664 14)⟩,Z1805,(R Z2665 u113 113),Z3861⟩,⟨⟨(R u68 Z1016 68),Z7323,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u103 Z2064 103),(R u128 Z2905 128),(R (R Z5020 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6718,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),Z7641,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2254,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z493,(R Z6870 u46 46),Z493,Z493⟩,(R u96 Z1528 96),Z2463,Z3637⟩,⟨⟨(R u65 Z851 65),(R Z7114 u46 46),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u68 Z1853 68),(R u114 Z2707 114),(R (R (R (R Z4906 u15 15) u27 27) u79 79) u91 91)⟩,⟨⟨Z1076,Z7365,Z1076,Z1076⟩,(R u121 Z2125 121),(R u121 Z2935 121),Z5057⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R Z6744 u46 46),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1328,(R Z7701 u46 46),Z1328,Z1328⟩,Z2285,Z3341⟩,⟨⟨(R u4 Z560 4),Z6933,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u96 Z1637 96),(R u128 Z2496 128),Z3727⟩,⟨⟨(R u114 Z908 114),(R Z7163 u46 46),(R u114 Z908 114),(R u114 Z908 114)⟩,(R u38 Z1937 38),(R u117 Z2751 117),(R (R Z4933 u15 15) u79 79)⟩,⟨⟨Z1119,Z7429,Z1119,Z1119⟩,Z2175,(R u121 Z2976 121),(R (R Z5213 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5481 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1167,(R Z7470 u46 46),Z1167,Z1167⟩,Z2209,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z378 68),Z6783,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1444 u91 91),(R Z7792 u46 46),(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2336,Z3456⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z7042,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R u114 Z1746 114),Z2635,Z3799⟩,⟨⟨(R u4 Z986 4),Z7294,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u103 Z2026 103),Z2878,(R (R Z4970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6280 u46 46),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1213 96),(R Z7574 u46 46),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2233,Z3098⟩,⟨⟨Z436,Z6826,Z436,Z436⟩,Z1499,Z2428,Z3581⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z7071,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,(R u4 Z1822 4),Z2683,Z3874⟩,⟨⟨(R u53 Z1032 53),Z7333,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2076,(R u57 Z2918 57),(R (R Z5026 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u38 (R u14 Z248 14) 38),Z6724,(R u38 (R u14 Z248 14) 38),(R u38 (R u14 Z248 14) 38)⟩,⟨(R u121 Z1279 121),Z7647,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2267,(R u128 Z3245 128)⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),Z6886,(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,Z1553,(R (R Z2478 u46 46) u64 64),Z3644⟩,⟨⟨Z869,(R Z7124 u46 46),Z869,Z869⟩,(R u68 Z1860 68),(R u53 Z2729 53),(R (R Z4913 u15 15) u79 79)⟩,⟨⟨(R Z1100 u54 54),(R Z7388 u46 46),(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2136,(R u121 Z2941 121),Z5070⟩⟩,⟨⟨⟨(R u4 Z340 4),Z6754,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1335,(R Z7727 u46 46),Z1335,Z1335⟩,Z2291,Z3357⟩,⟨⟨(R u4 Z566 4),(R Z6942 u46 46),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u128 (R u96 Z1645 96) 128),Z2502,Z3733⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R Z7184 u46 46),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,(R (R (R u38 Z1950 38) u46 46) u54 54),(R u117 (R u114 Z2786 114) 117),(R (R Z4943 u15 15) u79 79)⟩,⟨⟨Z1123,Z7434,Z1123,Z1123⟩,Z2179,Z2999,Z5225⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),(R (R Z5493 u27 27) u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1179,(R Z7483 u46 46),Z1179,Z1179⟩,Z2216,Z3086⟩,⟨⟨(R u1 Z389 1),Z6788,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u61 61),Z7803,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2347,Z3489⟩,⟨⟨(R Z650 u78 78),Z7055,(R Z650 u78 78),(R Z650 u78 78)⟩,(R (R Z1787 u3 3) u39 39),Z2647,Z3829⟩,⟨⟨Z992,Z7298,Z992,Z992⟩,Z2030,(R u128 Z2890 128),(R (R Z4975 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6456,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1221,Z7586,Z1221,Z1221⟩,Z2238,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z464 u2 2),Z6839,(R Z464 u2 2),(R Z464 u2 2)⟩,(R u14 Z1508 14),(R u103 Z2438 103),Z3586⟩,⟨⟨(R u96 Z804 96),Z7076,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u4 Z1831 4),(R u114 Z2693 114),Z3878⟩,⟨⟨(R u117 Z1058 117),Z7343,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u57 Z2089 57),(R u57 Z2926 57),(R (R Z5035 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z279 u66 66) u78 78) u102 102),Z6733,(R (R (R Z279 u66 66) u78 78) u102 102),(R (R (R Z279 u66 66) u78 78) u102 102)⟩,⟨Z1302,(R Z7656 u46 46),Z1302,Z1302⟩,Z2272,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z6892,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,(R (R Z1577 u15 15) u32 32),Z2485,Z3691⟩,⟨⟨(R (R Z890 u2 2) u50 50),Z7132,(R (R Z890 u2 2) u50 50),(R (R Z890 u2 2) u50 50)⟩,Z1871,(R u117 Z2737 117),(R (R Z4920 u15 15) u79 79)⟩,⟨⟨Z1107,Z7411,Z1107,Z1107⟩,Z2163,(R u62 (R u57 Z2947 57) 62),(R (R Z5101 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z6767,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1339,Z7743,Z1339,Z1339⟩,Z2295,Z3386⟩,⟨⟨(R u68 Z581 68),Z6972,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u128 (R u96 Z1651 96) 128),(R u114 Z2599 114),Z3753⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z7195,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,(R u103 Z2008 103),(R u53 Z2817 53),(R (R Z4948 u15 15) u79 79)⟩,⟨⟨Z1127,Z7442,Z1127,Z1127⟩,Z2183,(R u57 Z3010 57),Z5282⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20525 ok20525)
