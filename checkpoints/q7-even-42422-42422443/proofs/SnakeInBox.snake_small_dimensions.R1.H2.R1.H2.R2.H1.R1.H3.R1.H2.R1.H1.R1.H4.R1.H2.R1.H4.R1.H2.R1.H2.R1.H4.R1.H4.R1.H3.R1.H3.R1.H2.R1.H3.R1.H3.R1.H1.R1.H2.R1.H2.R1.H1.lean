import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s31872 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473723) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 9297969755648862617644) (lf 1384489) (lf 1384489)) (node (lf 6241787973) (lf 9371927891819419615318) (lf 6241787973) (lf 6241787973)) (node (lf 136905372803273) (lf 90169483231246) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7379454317793767374980) (lf 3441009) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040583345) (lf 7896044232040197341236) (lf 16040583345) (lf 16040583345)) (node (lf 122610110881991) (lf 1022438071222370318) (lf 122610110881991) (lf 122610110881991)) (node (lf 1974385) (lf 7231844335302459260950) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 1035926879268028468) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 16107044918) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 10738425888) (lf 15101305051) (lf 15101305051)) (node (lf 8523800679) (lf 104464342564896) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214813711) (lf 15301640197) (lf 2214813711) (lf 2214813711)) (node (lf 104465954111648) (lf 16107044942) (lf 104465954111648) (lf 104465954111648)) (node (lf 843875) (lf 1022439175163199568) (lf 843875) (lf 843875)) (node (lf 3227907) (lf 122058139484216) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3359055) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 9150422824656682041388) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 9298276025712291807322) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811051) (lf 8117504219226196017166) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 126455917625396) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348809) (lf 1022438071625023508) (lf 53332287348809) (lf 53332287348809)) (node (lf 1085498367919390896) (lf 8191210135125922136086) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117657878806662) (lf 123154362794038) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524279136281) (lf 1117019159478976566) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825364451415) (lf 1022425978204897318) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466164312) (lf 8560118002699601379364) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375530511) (lf 16912539772) (lf 6375530511) (lf 6375530511)) (node (lf 125357748953220) (lf 1135030259721961550) (lf 125357748953220) (lf 125357748953220)) (node (lf 128108474179749) (lf 16846143582) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178773) (lf 108864402407486) (lf 3178773) (lf 3178773)))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 136350985551916) (lf 12550758563) (lf 12550758563)) (node (lf 131956429430984) (lf 9372026979807314968678) (lf 131956429430984) (lf 131956429430984)) (node (lf 9224444023323630321834) (lf 7231862348601457147924) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 810742499986800684) (lf 5435957263) (lf 5435957263)) (node (lf 3691405347) (lf 8486529193584326639668) (lf 3691405347) (lf 3691405347)) (node (lf 1117015867454570696) (lf 1022439171270885398) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2007267) (lf 8117288053041151606810) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 12483354682) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 119859250413626) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139653010940122) (lf 124806918275128) (lf 139653010940122) (lf 139653010940122)) (node (lf 1121530463204868280) (lf 101166210285606) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1335331) (lf 1117018059967332359) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 123159932829786) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 104463000387596) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 118760544075846) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3539301) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 9298194935630231552044) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 1022438071088152588) (lf 14698569923) (lf 14698569923)) (node (lf 15906676909) (lf 8191291198819703324692) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 1135001673158066220) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 963872580610506806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610379350171) (lf 1022407286104293408) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121131109) (lf 120956614574106) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805797005) (lf 123154362794062) (lf 10805797005) (lf 10805797005)) (node (lf 4228341815) (lf 9371927876426256826426) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738332016672) (lf 16845881406) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 139105000128748) (lf 118759067680816) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 125905692598437) (lf 1135043453861691397) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012101) (lf 138553766936676) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 8117243010447808053262) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375413) (lf 127558113624156) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3309885) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 11543167020) (lf 7046766631) (lf 7046766631)) (node (lf 6241689613) (lf 9150666042126304673878) (lf 6241689613) (lf 6241689613)) (node (lf 8855486620552901755048) (lf 101164599672846) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885787659) (lf 3391859) (lf 2885787659) (lf 2885787659)) (node (lf 16040386703) (lf 8855274923874838855732) (lf 16040386703) (lf 16040386703)) (node (lf 135804250415255) (lf 16845488142) (lf 135804250415255) (lf 135804250415255)) (node (lf 13577312605488510795824) (lf 87970996813846) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243022086067363844) (lf 1135006071204577332) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 34638307680295) (lf 1035945568885194806) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 124805576097828) (lf 1826911) (lf 1826911)) (node (lf 7986798647) (lf 7969930276531855818784) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228128791) (lf 15435874309) (lf 4228128791) (lf 4228128791)) (node (lf 13624713411) (lf 981902372551442510) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 16846028880) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 1044942872669356092) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3490127) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 981879282807193644) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 9298185957018279116896) (lf 1712209) (lf 1712209)) (node (lf 1941731) (lf 118756785979406) (lf 1941731) (lf 1941731))) (node (node (lf 11610988683) (lf 3506557) (lf 11610988683) (lf 11610988683)) (node (lf 1974449) (lf 139650057355316) (lf 1974449) (lf 1974449)) (node (lf 66526963769369) (lf 16845537300) (lf 66526963769369) (lf 66526963769369)) (node (lf 958563) (lf 108861718052886) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 131950455947318) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 1135043453861691446) (lf 12416622761) (lf 12416622761)) (node (lf 8523604059) (lf 1044959919260631078) (lf 8523604059) (lf 8523604059)) (node (lf 136905775456473) (lf 999889283538452516) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10551960982613441822734) (lf 17046757502) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 56630687948871) (lf 1117019159478976590) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 666609714691473420) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293461) (lf 118760007204926) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1237127) (lf 3490139) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 8265123224305089069100) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898621072) (lf 9372081028500401651824) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 925805) (lf 96766955749396) (lf 925805) (lf 925805))) (node (node (lf 3288604689) (lf 94567060324396) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 9371972909123995729972) (lf 12550824099) (lf 12550824099)) (node (lf 9150593986187843141784) (lf 16845553686) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023651) (lf 91269800181786) (lf 2023651) (lf 2023651))) (node (node (lf 14563942553) (lf 1035930177802911802) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078618) (lf 131953878499386) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690051161) (lf 1044959920468590648) (lf 53332690051161) (lf 53332690051161)) (node (lf 1007707) (lf 8191291208715307974694) (lf 1007707) (lf 1007707))) (node (node (lf 12013838499) (lf 1135032459483644004) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 136354072559706) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 8191345237617185357836) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162407) (lf 127556637229126) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384583) (lf 3457383) (lf 1384583) (lf 1384583)) (node (lf 1062946280693907620) (lf 9298276000423524368428) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106587207) (lf 1022398488803180558) (lf 48934106587207) (lf 48934106587207)) (node (lf 7584211047) (lf 120956211920916) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 837768495663366196) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 1135009369000722486) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675210) (lf 124805307662368) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7852564533) (lf 90170691190816) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832328845) (lf 136347495546887) (lf 14832328845) (lf 14832328845)) (node (lf 1564859) (lf 9298185936127558189114) (lf 1564859) (lf 1564859)) (node (lf 123710025179345) (lf 15235317828) (lf 123710025179345) (lf 123710025179345)) (node (lf 14093884496544902529118) (lf 127555160834096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526037914533249156) (lf 1144050653854679160) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443769540) (lf 138553901154406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404901) (lf 7010456380421731205134) (lf 132506789404901) (lf 132506789404901)) (lf 3408183)))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 1144008871808253996) (lf 3825606697) (lf 3825606697)) (node (lf 12249124504285802479628) (lf 8855446081551400173658) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 909421) (lf 8117423154432903200782) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731369614) (lf 1008905279020580916) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 135804116066455) (lf 1022408384810631188) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507191877809) (lf 101165136543766) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 1144013270459334708) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 1135026961187029046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510338139) (lf 1022435873675477028) (lf 6510338139) (lf 6510338139)) (node (lf 16712130775) (lf 8191345248612301635616) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375858209) (lf 16107233392) (lf 6375858209) (lf 6375858209)) (node (lf 14161633475) (lf 1144031961552699470) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 1044959922616074328) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 13959299132) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3473751) (lf 303109) (lf 303109)) (node (lf 3959775243) (lf 1135001672419491884) (lf 3959775243) (lf 3959775243)) (node (lf 62128917192783) (lf 9372026976508780085344) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958115) (lf 127552879132686) (lf 1958115) (lf 1958115))) (node (node (lf 5301739535) (lf 3408255) (lf 5301739535) (lf 5301739535)) (node (lf 16174686381) (lf 8265123228703135580212) (lf 16174686381) (lf 16174686381)) (node (lf 12691900407449987383320) (lf 1022408384944848918) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 974931) (lf 118757322850326) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 138546787041287) (lf 5972893717) (lf 5972893717)) (node (lf 16711622809) (lf 963872580610670650) (lf 16711622809) (lf 16711622809)) (node (lf 8523604047) (lf 138000520937520) (lf 8523604047) (lf 8523604047)) (node (lf 136905641238713) (lf 108862657576996) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1297089471455625232) (lf 1144031962157006934) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023060679) (lf 1144052852273938510) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 87970325725196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293463) (lf 127556100358206) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204807) (lf 3375457) (lf 204807) (lf 204807)) (node (lf 26941055082509) (lf 9150566939844758159404) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 1022405085738827788) (lf 5839151171) (lf 5839151171)) (node (lf 7315693613) (lf 855765297222090772) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 11543830572) (lf 10805715087) (lf 10805715087)) (node (lf 31339638579237) (lf 9371981916323250487348) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278171) (lf 1022418280818081818) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056403) (lf 10335256602) (lf 2056403) (lf 2056403))) (node (node (lf 6107389979) (lf 1116994971229945914) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504365) (lf 8412679170193105797178) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690018337) (lf 124807723647036) (lf 53332690018337) (lf 53332690018337)) (node (lf 2056411) (lf 127554489745446) (lf 2056411) (lf 2056411))) (node (node (lf 1351717) (lf 1117019160485757030) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 126458870415456) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498697) (lf 5534689832924518449166) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375405) (lf 120960238452816) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384581) (lf 3309929) (lf 1384581) (lf 1384581)) (node (lf 1062946280693858444) (lf 98961281433652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106488855) (lf 1022407284896333838) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449927759) (lf 5903651740395191353366) (lf 7449927759) (lf 7449927759))) (node (node (lf 10134659219) (lf 12080021509) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 131948912164918) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 1022431475360464928) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980549861) (lf 8191183119025716002848) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832279693) (lf 14362386518) (lf 14832279693) (lf 14832279693)) (node (lf 12819308721) (lf 9298276008120105762874) (lf 12819308721) (lf 12819308721)) (node (lf 123709890961569) (lf 1022438074980466758) (lf 123709890961569) (lf 123709890961569)) (node (lf 115457101795695841518534718) (lf 7674737348549831868472) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 56628540153895) (lf 6862999537914772619308) (lf 56628540153895) (lf 56628540153895)) (node (lf 745547) (lf 139654083887216) (lf 745547) (lf 745547)) (node (lf 136905372803303) (lf 8191048001141289992206) (lf 136905372803303) (lf 136905372803303)) (lf 3178809)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 8043618180232095678508) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 9298185953719744233562) (lf 44535523106831) (lf 44535523106831)) (node (lf 909411) (lf 107761669537806) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 3473785) (lf 11476787339) (lf 11476787339)) (node (lf 1369121227708629008) (lf 117659824472116) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9076770979996205891734) (lf 1022421578950361108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132506789224625) (lf 10066821142) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84023517546404981246148614) (lf 1089590) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 1135030259721961526) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825498701903) (lf 1022413883576811558) (lf 69825498701903) (lf 69825498701903)) (node (lf 2039929) (lf 91270471270436) (lf 2039929) (lf 2039929))) (node (node (lf 4228079631) (lf 16644104312) (lf 4228079631) (lf 4228079631)) (node (lf 11953940559313576148996) (lf 1135026961187029070) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307766132933) (lf 1044959922884509788) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244301) (lf 14898937916) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1351813) (lf 3227993) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 9372026978707803340900) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859787) (lf 7969714097152671875092) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 9371927873127721943092) (lf 1466419) (lf 1466419)) (node (lf 136903762043081) (lf 1022425977131155478) (lf 136903762043081) (lf 136903762043081)) (node (lf 679987) (lf 127553416003606) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 102263507501114) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665770) (lf 1116994970222968890) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699612375) (lf 1022438073504071728) (lf 140202699612375) (lf 140202699612375)) (node (lf 1121531563521933496) (lf 120957285662756) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15100813457) (lf 1144037459715145824) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 131955757547606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288167) (lf 96766418878476) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522847) (lf 120959433146436) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598033) (lf 3375461) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 9298167914032467279916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12470404365078690807826) (lf 124803965485068) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16175177957) (lf 104463537258516) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 1035922481355735084) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 9298276004821570879540) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357961242) (lf 1022438072027676698) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1728691) (lf 8191291202118238208026) (lf 1728691) (lf 1728691))) (node (node (lf 14698111115) (lf 1089614) (lf 14698111115) (lf 14698111115)) (node (lf 1423171021246464044) (lf 8412697184591615311930) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332555735073) (lf 127558583386172) (lf 53332555735073) (lf 53332555735073)) (node (lf 14020088513050675347516) (lf 104465416306736) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414891845003001860) (lf 1144040758250029158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 139653010145376) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 7010438366023221690382) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211569) (lf 120960775323736) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646737) (lf 3506539) (lf 1646737) (lf 1646737)) (node (lf 12819243175) (lf 1035926877187260468) (lf 12819243175) (lf 12819243175)) (node (lf 103367511432038389123694614) (lf 1022425976594284558) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1974511) (lf 8117261029244364079126) (lf 1974511) (lf 1974511))) (node (node (lf 10403111059) (lf 1008905281637974068) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319124) (lf 14630469686) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389369947) (lf 1130525562998865952) (lf 8389369947) (lf 8389369947)) (node (lf 8523817079) (lf 10737909792) (lf 8523817079) (lf 8523817079))) (node (node (lf 120957017735308) (lf 14630469639) (lf 120957017735308) (lf 120957017735308)) (node (lf 104465954111648) (lf 14630469710) (lf 104465954111648) (lf 104465954111648)) (node (lf 1013431976714698912) (lf 16845946950) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148555360443547838) (lf 114361557975096) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10847144912192706764806) (lf 8043591158634331406380) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 119860392116362) (lf 8265123247394833252438) (lf 119860392116362) (lf 119860392116362)) (node (lf 132506789388489) (lf 7674566188674247294990) (lf 132506789388489) (lf 132506789388489)) (lf 3309881))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 9371756731943835041836) (lf 2751782949) (lf 2751782949)) (node (lf 5436383245) (lf 8855446079352376918102) (lf 5436383245) (lf 5436383245)) (node (lf 136905372803241) (lf 7674593210272011567118) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 16040468623) (lf 8043618184630142189620) (lf 16040468623) (lf 16040468623)) (node (lf 135804653084887) (lf 1130525561790906382) (lf 135804653084887) (lf 135804653084887)) (node (lf 62129454063665) (lf 7674566193072293806102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 1035926879402246196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 16643981366) (lf 34638441930791) (lf 34638441930791)) (node (lf 16980353243) (lf 16845635616) (lf 16980353243) (lf 16980353243)) (node (lf 8523800663) (lf 8191237162221244547104) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228128795) (lf 15301910628) (lf 4228128795) (lf 4228128795)) (node (lf 12349472928) (lf 16643981390) (lf 12349472928) (lf 12349472928)) (node (lf 811075) (lf 1044959922079203408) (lf 811075) (lf 811075)) (node (lf 3293443) (lf 127555697705016) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3408207) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 9297996777246626889772) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465358) (lf 9372081016405773746266) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 614443) (lf 8191291195521168441358) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 131953475846196) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769431) (lf 1022439171136667668) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085498367650955440) (lf 8560145016600784257046) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1253401) (lf 125353251864630) (lf 1253401) (lf 1253401)) (node (lf 11511025036863824265240) (lf 1135033558256894006) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376087639) (lf 1022435873809694758) (lf 6376087639) (lf 6376087639)) (node (lf 13872496543863466164280) (lf 101166076067876) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375858199) (lf 17046683653) (lf 6375858199) (lf 6375858199)) (node (lf 1630279) (lf 1144037459110920270) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 15571116136) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195157) (lf 7969930293024530235454) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 138550008840236) (lf 12550758539) (lf 12550758539)) (node (lf 123159329702032) (lf 9298276032309361573990) (lf 123159329702032) (lf 123159329702032)) (node (lf 1941613) (lf 8191093040436098662420) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 94567060127788) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 8855464075059188760628) (lf 12550840499) (lf 12550840499)) (node (lf 1008925627905540248) (lf 1130525562327777302) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007251) (lf 8191075029336124031002) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 963872583899070522) (lf 12416393365) (lf 12416393365)) (node (lf 105015911276699) (lf 123157785346106) (lf 105015911276699) (lf 105015911276699)) (node (lf 139653010940118) (lf 1022421581366280248) (lf 139653010940118) (lf 139653010940118)) (node (lf 2056315) (lf 11140562982) (lf 2056315) (lf 2056315))) (node (node (lf 2617548835) (lf 1117018060974129252) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 125358956118106) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 107761535320076) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227941) (lf 8191345269503022563398) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 9371981911925203976236) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1044959917515800588) (lf 14698569875) (lf 14698569875)) (node (lf 16980484269) (lf 114359142055956) (lf 16980484269) (lf 16980484269))) (node (node (lf 7674638256168252850316) (lf 1144008872278605868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568007182266614972436) (lf 981886979388424246) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610245066955) (lf 1022408385615937568) (lf 122610245066955) (lf 122610245066955)) (node (lf 8121131061) (lf 122056126218266) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832378011) (lf 125353386082382) (lf 14832378011) (lf 14832378011)) (node (lf 69823216705591) (lf 8855446063959214129210) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212121) (lf 1022425980218163268) (lf 123710025212121) (lf 123710025212121)) (node (lf 139105000128732) (lf 8191345257408394657840) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 125906229502117) (lf 1135043453861691399) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335817) (lf 139653278580836) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642281) (lf 8191029986742780477454) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 127558247841886) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 981879282806997036) (lf 3288670245) (lf 3288670245)) (node (lf 12249124504285802479684) (lf 9298239994716249522262) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 9150634525732254580904) (lf 990869989521588238) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5033271307) (lf 3424627) (lf 5033271307) (lf 5033271307)) (node (lf 855780697633505422) (lf 9297996781644673400884) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 118211661586583) (lf 1022399588717477908) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577312604388730732592) (lf 90170020102166) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147925139) (lf 1144013269854748677) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 1117010363385823286) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 137999715631140) (lf 53332690034775) (lf 53332690034775)) (node (lf 7986667575) (lf 8191291205416773091360) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612439) (lf 15436128358) (lf 6375612439) (lf 6375612439)) (node (lf 14161584323) (lf 1008923970718318670) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 1022438076188426328) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 13153894460) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1008900880974069804) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 9371972933313251541088) (lf 6510223439) (lf 6510223439)) (node (lf 2056429) (lf 8191345238716696985614) (lf 2056429) (lf 2056429))) (node (node (lf 11611021453) (lf 3539325) (lf 11611021453) (lf 11611021453)) (node (lf 11879686313) (lf 8265105214304626065460) (lf 11879686313) (lf 11879686313)) (node (lf 12691792317210438467608) (lf 1022401787874983958) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 958547) (lf 7969930271034297679894) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 136348502523958) (lf 5972893719) (lf 5972893719)) (node (lf 12416622745) (lf 1144050653250650166) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418639) (lf 15235072038) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905775456441) (lf 11006345252) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1318945) (lf 1035945571099918422) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1135039055815114830) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 8191020978444014092300) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326229) (lf 8191345265104976052286) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3539291) (lf 1368199) (lf 1368199)) (node (lf 33538124898341) (lf 8412697176895033917484) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080987069898621072) (lf 1022395190134030348) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7584194605) (lf 7010591491709087449108) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 11543085061) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 8855473082258443518004) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454455960) (lf 1022405086678351898) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2023635) (lf 96767358402586) (lf 2023635) (lf 2023635))) (node (node (lf 14564139161) (lf 1035930177937129530) (lf 14564139161) (lf 14564139161)) (node (lf 1126004372998013082) (lf 136351925076026) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690051153) (lf 15235219512) (lf 53332690051153) (lf 53332690051153)) (node (lf 1007675) (lf 114360350015526) (lf 1007675) (lf 1007675))) (node (node (lf 11476983971) (lf 1144039658604183652) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 138553095848026) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 120955675049996) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 8191327260602071187536) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646727) (lf 3506535) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 9372062976718496792620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106587159) (lf 1022399588314824718) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523751535) (lf 8560289130689348747284) (lf 8523751535) (lf 8523751535))) (node (node (lf 5570207763) (lf 837768490630152199) (lf 5570207763) (lf 5570207763)) (node (lf 99517816152213) (lf 1144016568389681206) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675162) (lf 1022421579755667488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980582645) (lf 8191102054232423186464) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805747853) (lf 136348502523982) (lf 10805747853) (lf 10805747853)) (node (lf 17114325179) (lf 9371972912422530613306) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179297) (lf 16845930564) (lf 123710025179297) (lf 123710025179297)) (node (lf 14093884496544902529086) (lf 855785088431390776) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526040113556504708) (lf 1144052852743716988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 139653412798566) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 7231817309306648477710) (lf 136904835916005) (lf 136904835916005)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 837764093925867564) (lf 7046832169) (lf 7046832169)) (node (lf 12249124504285802430476) (lf 9298167939321234718810) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 893027) (lf 8191210130727875624974) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176731336846) (lf 1080962874132250676) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 9076798002144061571270) (lf 1022413882368851988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057856721) (lf 972859988790181910) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3691192343) (lf 102263507337270) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 1144034160575987766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332690001999) (lf 1044959919126413348) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114783975) (lf 120957017227296) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127759) (lf 16643981317) (lf 1812127759) (lf 1812127759)) (node (lf 8338874188302428700867) (lf 1008926169741606990) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 15235481688) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 14496235580) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3490135) (lf 565253) (lf 565253)) (node (lf 1417387) (lf 1144008871808450604) (lf 1417387) (lf 1417387)) (node (lf 53331750412305) (lf 9372081019704308629600) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056431) (lf 7010438369321756573716) (lf 2056431) (lf 2056431))) (node (node (lf 5301723147) (lf 3441023) (lf 5301723147) (lf 5301723147)) (node (lf 132503030833297) (lf 8412697181293080428596) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509769) (lf 1022413882503069718) (lf 123709622509769) (lf 123709622509769)) (node (lf 974899) (lf 8191345243114743496726) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 138547525812278) (lf 3825475609) (lf 3825475609)) (node (lf 1116994424494424216) (lf 1008908577555464250) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123710025195735) (lf 1022425978875985968) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905641107641) (lf 8191291207615796346916) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319065) (lf 1144034161046044762) (lf 1319065) (lf 1319065)) (node (lf 127008023044291) (lf 119861129461846) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 8191093036038052151308) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326231) (lf 108864805060676) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598023) (lf 3408225) (lf 598023) (lf 598023)) (node (lf 33538393350157) (lf 9298140892434703007788) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839151123) (lf 1022407284762116108) (lf 5839151123) (lf 5839151123)) (node (lf 1024109) (lf 999880487445430292) (lf 1024109) (lf 1024109))) (node (node (lf 11879456911) (lf 1026915281966759980) (lf 11879456911) (lf 11879456911)) (node (lf 33538661834789) (lf 9150666023434607001652) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232909905947) (lf 124804905009178) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056371) (lf 7674701303260138422298) (lf 2056371) (lf 2056371))) (node (node (lf 12550627475) (lf 1135009369605242938) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 9150548933142830039098) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 124807857881148) (lf 53332689952801) (lf 53332689952801)) (node (lf 2056379) (lf 101166881374256) (lf 2056379) (lf 2056379))) (node (node (lf 55528894341157) (lf 1135033558861054054) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159881) (lf 131956428636256) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498665) (lf 7010429358823966933006) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440941) (lf 122059750096976) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646725) (lf 3359083) (lf 1646725) (lf 1646725)) (node (lf 11879669927) (lf 12080037940) (lf 11879669927) (lf 11879669927)) (node (lf 52232641372183) (lf 1022408384407977998) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523735119) (lf 7010456384819777716246) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094675) (lf 12080685108) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 138546787237942) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 1022435873407041568) (lf 1810525) (lf 1810525)) (node (lf 16980549813) (lf 101165807632416) (lf 16980549813) (lf 16980549813))) (node (node (lf 87971266199692) (lf 14362402902) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819308705) (lf 9372062984415078187066) (lf 12819308705) (lf 12819308705)) (node (lf 123709890896033) (lf 1022439174492110918) (lf 123709890896033) (lf 123709890896033)) (node (lf 140203773386943) (lf 8117459206319666413624) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10846928731713944436742) (lf 810742496161595436) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6107553867) (lf 138555109113976) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404873) (lf 84671925010446) (lf 132506789404873) (lf 132506789404873)) (lf 3211577)))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 8264979109117012951084) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784527) (lf 9371972930014716657754) (lf 52232238784527) (lf 52232238784527)) (node (lf 909387) (lf 7674737325460087685134) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 1369155862660448272) (lf 119858847760436) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 9076798002144061472918) (lf 1022425976996937748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367919587536) (lf 7674701301061115166742) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83573018345606) (lf 117656804573238) (lf 83573018345606) (lf 83573018345606)) (node (lf 31339772813337) (lf 1144037459110920246) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338127) (lf 1022418281623388198) (lf 6510338127) (lf 6510338127)) (node (lf 66528306077785) (lf 8191147092427720228900) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6375563279) (lf 16912449541) (lf 6375563279) (lf 6375563279)) (node (lf 109964384813188) (lf 1144034160575987790) (lf 109964384813188) (lf 109964384813188)) (node (lf 130307766132901) (lf 15235514460) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260685) (lf 15570108476) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1613957) (lf 3277145) (lf 1613957) (lf 1613957)) (node (lf 1400995) (lf 125355869110316) (lf 1400995) (lf 1400995)) (node (lf 62128917192721) (lf 9372063007504822370404) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859755) (lf 8191075026037589147668) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 9060139013) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 8855446060660679245876) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043033) (lf 1022431474689376278) (lf 136903762043033) (lf 136903762043033)) (node (lf 111830139851395718072385586) (lf 7010483408616565243930) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 102263641718842) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 1135009369000886330) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1144037465621479638) (lf 1130525564072607792) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121531563521802424) (lf 122056797306916) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1843361) (lf 1035953267547095140) (lf 1843361) (lf 1843361)) (node (lf 1035945575462789254) (lf 136353804124246) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608413863) (lf 101164465455116) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178785) (lf 127556503011396) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335897) (lf 3391845) (lf 335897) (lf 335897)) (node (lf 90673421238057828838834188) (lf 9371954890327439704108) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698602707) (lf 1022421578413490188) (lf 14698602707) (lf 14698602707)) (node (lf 16980517101) (lf 8191237155624174780436) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940557) (lf 1080958477629521964) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 9372080995515052818484) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 1130525562596212762) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9224480056518695862450) (lf 114359544709146) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698373275) (lf 1105998) (lf 14698373275) (lf 14698373275)) (node (lf 1423205656064114740) (lf 8855419042361449857082) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 53332287299617) (lf 811068) (lf 53332287299617) (lf 53332287299617)) (node (lf 14020088513050138345532) (lf 107763951239216) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414894044227608580) (lf 1135039056553410672) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638012103) (lf 126459138850916) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227497) (lf 7231799294908138962958) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244337) (lf 122060286967896) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1384601) (lf 3285391) (lf 1384601) (lf 1384601)) (node (lf 11879637135) (lf 1135006070465806388) (lf 11879637135) (lf 11879637135)) (node (lf 122610110882003) (lf 936826794463068174) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114718439) (lf 8191048005539336503318) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 1026919680013271092) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 15033172022) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389402717) (lf 1044959918857977888) (lf 8389402717) (lf 8389402717)) (node (lf 8121147495) (lf 7674701306558673305632) (lf 8121147495) (lf 8121147495))) (node (node (lf 120956615032972) (lf 14630838362) (lf 120956615032972) (lf 120956615032972)) (node (lf 12752191664) (lf 15033172046) (lf 12752191664) (lf 12752191664)) (node (lf 1013431976446263456) (lf 1022435876628267088) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1148555359906676926) (lf 118759604551736) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10847144912192639614982) (lf 8264952087519248678956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436432453) (lf 8855419057754612645974) (lf 5436432453) (lf 5436432453)) (node (lf 132506789388457) (lf 8117288046444081840142) (lf 132506789388457) (lf 132506789388457)) (lf 3359035))))) (node (node (node (node (node (lf 548871) (lf 3522875) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 837764092583657516) (lf 3288670247) (lf 3288670247)) (node (lf 6241787917) (lf 9298167937122211463254) (lf 6241787917) (lf 6241787917)) (node (lf 9150666052579048063176) (lf 91268994875406) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 12819193999) (lf 8264979113515059462196) (lf 12819193999) (lf 12819193999)) (node (lf 122610110881943) (lf 1044959917650018318) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510992464) (lf 8117288050842128351254) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1243006692703223812) (lf 1135006070465789957) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638441930775) (lf 16912449590) (lf 34638441930775) (lf 34638441930775)) (node (lf 16980386013) (lf 1022408385884373028) (lf 16980386013) (lf 16980386013)) (node (lf 8523800631) (lf 107762877497376) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375612443) (lf 15301640199) (lf 6375612443) (lf 6375612443)) (node (lf 4765294659) (lf 16912449614) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 13959454800) (lf 811043) (lf 811043)) (node (lf 3416479) (lf 999903577189630012) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3440975) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 9371783753541599313964) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929432590) (lf 8486529217773582450784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 109412288176133264657432618) (lf 114358739402766) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3020038157) (lf 3441021) (lf 3020038157) (lf 3020038157)) (node (lf 1450153) (lf 136351522422836) (lf 1450153) (lf 1450153)) (node (lf 66526426882073) (lf 1044959918052671508) (lf 66526426882073) (lf 66526426882073)) (node (lf 1085497268139327664) (lf 104463671476246) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1677910037) (lf 126452763508790) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289750265880) (lf 1144040757645852726) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825364451407) (lf 1022438072832983078) (lf 69825364451407) (lf 69825364451407)) (node (lf 13872496543863466033208) (lf 855774093315112996) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375858191) (lf 17046741118) (lf 6375858191) (lf 6375858191)) (node (lf 47834058006599) (lf 1135032458745249870) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041039229092) (lf 16846225512) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227925) (lf 8191291221909447508030) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 3440987) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 131955422724240) (lf 9372063008604333998182) (lf 131955422724240) (lf 131955422724240)) (node (lf 7584194661) (lf 90169885884436) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 837764097616855084) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 9150611980239078457396) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867454570648) (lf 1044959918186889238) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2007219) (lf 87971265249306) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 1026922978548154426) (lf 14563877013) (lf 14563877013)) (node (lf 105015911211163) (lf 125356808634426) (lf 105015911211163) (lf 105015911211163)) (node (lf 139652943790294) (lf 1022435875017654328) (lf 139652943790294) (lf 139652943790294)) (node (lf 1024123) (lf 104464745218086) (lf 1024123) (lf 1024123))) (node (node (lf 2886000675) (lf 1135032458745249797) (lf 2886000675) (lf 2886000675)) (node (lf 5973286983) (lf 126458467762266) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 8191291194421656813580) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260709) (lf 120959567364166) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3408231) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 9298239971626505338924) (lf 130304007577741) (lf 130304007577741)) (node (lf 981902380672499858) (lf 15234859020) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135039063399366828) (lf 118757188632596) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1204243) (lf 1144008872412823596) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 1008908577555300406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610245066907) (lf 1022413883174158368) (lf 122610245066907) (lf 122610245066907)) (node (lf 8389566565) (lf 127553684439066) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403094669) (lf 126452897726542) (lf 10403094669) (lf 10403094669)) (node (lf 8523341883) (lf 9298167921729048674362) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212113) (lf 1022431477776384068) (lf 123710025212113) (lf 123710025212113)) (node (lf 139105000063196) (lf 120958090969136) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 6641602578041397330052) (lf 1135043454599921784) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077641) (lf 131956831289446) (lf 15638077641) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 82472901722126) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473717)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 3825541157) (lf 1008900880973873196) (lf 3825541157) (lf 3825541157)) (node (lf 12249052440094292082700) (lf 9372081014206750490710) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 9150666052579047833768) (lf 9529950222) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812062219) (lf 3506547) (lf 1812062219) (lf 1812062219)) (node (lf 1071961176731369638) (lf 9371783757939645825076) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609976533143) (lf 1022405086275698708) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192074449) (lf 91269531746326) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147957909) (lf 1144013270325116980) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855654) (lf 1135024762163740726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332690034767) (lf 1022424878559035428) (lf 53332690034767) (lf 53332690034767)) (node (lf 17114800375) (lf 114359947362336) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228128783) (lf 15436144742) (lf 4228128783) (lf 4228128783)) (node (lf 13624729795) (lf 1080981565829988430) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 999917871176597592) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 13288128572) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3408215) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 1026915279751987244) (lf 3959791659) (lf 3959791659)) (node (lf 7583965263) (lf 8855473106447699329120) (lf 7583965263) (lf 7583965263)) (node (lf 1941707) (lf 120955809267726) (lf 1941707) (lf 1941707))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833321) (lf 9298122882434240004148) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691900403601495359512) (lf 1022405086409916438) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 958515) (lf 8191291199919214952470) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 138546787041285) (lf 2214797333) (lf 2214797333)) (node (lf 16711622837) (lf 1144052852273938486) (lf 16711622837) (lf 16711622837)) (node (lf 6376054863) (lf 16845684774) (lf 6376054863) (lf 6376054863)) (node (lf 136905775325369) (lf 8191210142822503530532) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6509830169) (lf 1080981567373705302) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 1144046255204073550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (node (lf 3162391) (lf 120959030493246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3277149) (lf 1630343) (lf 1630343)) (node (lf 33538124898317) (lf 8486484153190006341676) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 1022399588180606988) (lf 1728595) (lf 1728595)) (node (lf 8389501029) (lf 8191183112428646236180) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 11543814188) (lf 5436219409) (lf 5436219409)) (node (lf 837768498751226002) (lf 9150620987438333214772) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1794139) (lf 1022408385213284378) (lf 1794139) (lf 1794139)) (node (lf 2023603) (lf 101165404979226) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1080966174076698682) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 138550948364346) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690051105) (lf 16845832248) (lf 53332690051105) (lf 53332690051105)) (node (lf 2072827) (lf 118758396592166) (lf 2072827) (lf 2072827))) (node (node (lf 12013854883) (lf 1144039658738401380) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 139652607492186) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243941) (lf 122055186694156) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309863) (lf 118761215164496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3539303) (lf 1187973) (lf 1187973)) (node (lf 1062946280693907596) (lf 9372080991117006307372) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775721031) (lf 1022401787338113038) (lf 52232775721031) (lf 52232775721031)) (node (lf 7584211023) (lf 122055723565076) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812127763) (lf 98961281417223) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 639030) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029609626) (lf 1022424878290599968) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114405) (lf 91270202834976) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832378005) (lf 138547525812302) (lf 14832378005) (lf 14832378005)) (node (lf 2089151) (lf 9298239979323086733370) (lf 2089151) (lf 2089151)) (node (lf 123710025113761) (lf 1022431477910601798) (lf 123710025113761) (lf 123710025113761)) (node (lf 14093884496544902398014) (lf 12348522552) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412526040113757855876) (lf 1144052852877934716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 647243) (lf 136355548954736) (lf 647243) (lf 647243)) (node (lf 128108608659657) (lf 7674539167076483022862) (lf 128108608659657) (lf 128108608659657)) (lf 3473719)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 102266124582956) (lf 7046897705) (lf 7046897705)) (node (lf 44535523139599) (lf 9371954915616207143002) (lf 44535523139599) (lf 44535523139599)) (node (lf 893003) (lf 104463134605326) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176328683662) (lf 1135006070466002996) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8191327264458147414166) (lf 1022418280415428628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507057856689) (lf 990874387568099350) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691175955) (lf 8926117942) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730988573316399126) (lf 1080987063388209206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825498701911) (lf 15235055652) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114783959) (lf 122056528871456) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228079639) (lf 16644087928) (lf 4228079639) (lf 4228079639)) (node (lf 1613893) (lf 1080983764853276750) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 16846094424) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 999920069864292412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3178841) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 117659287601196) (lf 11611234467) (lf 11611234467)) (node (lf 7584096337) (lf 9298194966416557129828) (lf 7584096337) (lf 7584096337)) (node (lf 1958091) (lf 82473304375316) (lf 1958091) (lf 1958091))) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 8855419039062914973748) (lf 16174686377) (lf 16174686377)) (node (lf 136904298930391) (lf 1022418280549646358) (lf 136904298930391) (lf 136904298930391)) (node (lf 811091) (lf 120956346138646) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 139646903238710) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 1026922976333381690) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 1022431476434206768) (lf 140202833862875) (lf 140202833862875)) (node (lf 136904835801273) (lf 114360215797796) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813465) (lf 1144034161180262490) (lf 15100813465) (lf 15100813465)) (node (lf 963880284776317062) (lf 123159664394326) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563297027211302) (lf 90169349013516) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440927) (lf 114362363281476) (lf 3440927) (lf 3440927)))) (node (node (node (lf 204817) (lf 3490145) (lf 204817) (lf 204817)) (node (lf 33538124849165) (lf 9371927868729675431980) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586627) (lf 1022408384273760268) (lf 6107586627) (lf 6107586627)) (node (lf 8389500973) (lf 9932603412) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 1026915282100977708) (lf 14026940559) (lf 14026940559)) (node (lf 33538661834773) (lf 9298239976024551850036) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033349713947) (lf 1022421579353014298) (lf 50033349713947) (lf 50033349713947)) (node (lf 1859795) (lf 104463939911706) (lf 1859795) (lf 1859795))) (node (node (lf 14698111123) (lf 1135009369739460666) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 9298122885732774887482) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800657) (lf 124808529051708) (lf 53332555800657) (lf 53332555800657)) (node (lf 2072701) (lf 999895880608219184) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 1135033558995271782) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 136354475212896) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642343) (lf 81373390077966) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457325) (lf 127557308317776) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1253521) (lf 3391851) (lf 1253521) (lf 1253521)) (node (lf 12819243179) (lf 981883680853508148) (lf 12819243179) (lf 12819243179)) (node (lf 103367511432038939215151174) (lf 1022413881966198798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194343) (lf 7231817313704694988822) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 12080021511) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 139646433083446) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510321755) (lf 1022438072430329888) (lf 6510321755) (lf 6510321755)) (node (lf 16443547829) (lf 990879885126238240) (lf 16443547829) (lf 16443547829))) (node (node (lf 990879889287708812) (lf 14630469637) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12819243169) (lf 9372080998813587701818) (lf 12819243169) (lf 12819243169)) (node (lf 123709622460577) (lf 1044959921408114758) (lf 123709622460577) (lf 123709622460577)) (node (lf 1148555360443678942) (lf 108863999754296) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10847144904496058220550) (lf 98967589650476) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698504387) (lf 139654620758136) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404841) (lf 7010483402019495477262) (lf 132506789404841) (lf 132506789404841)) (lf 3227961)))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 15637749927) (lf 8412553061706957799468) (lf 15637749927) (lf 15637749927)) (node (lf 52232104534087) (lf 9298194960918998990938) (lf 52232104534087) (lf 52232104534087)) (node (lf 909355) (lf 108861181181966) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 123157382692916) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798001593970114710) (lf 1022431474555158548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367919587504) (lf 7969849206241004863510) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963853893275631750) (lf 119855693643830) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136309) (lf 1117018059967332406) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523620447) (lf 124805710315558) (lf 8523620447) (lf 8523620447)) (node (lf 66528305946681) (lf 96768029491236) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6375858203) (lf 16912523388) (lf 6375858203) (lf 6375858203)) (node (lf 1026930679425286276) (lf 1026943867054456910) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644037) (lf 16846127196) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293453) (lf 107764890763326) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3293529) (lf 1105927) (lf 1105927)) (node (lf 1532075) (lf 126455380754476) (lf 1532075) (lf 1532075)) (node (lf 132506252353737) (lf 9372081021903331885156) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056363) (lf 87970862596116) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 1089543) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 9298167918430513791028) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 1022435872735952918) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023669) (lf 7231844337501482516506) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 12482723845) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 1144016568389845050) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160269373654) (lf 1044959919931719728) (lf 123160269373654) (lf 123160269373654)) (node (lf 9187586568371679461560) (lf 127554355527716) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15100813465) (lf 1035953267681312868) (lf 15100813465) (lf 15100813465)) (node (lf 1035945575395639430) (lf 138552827412566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143297191) (lf 999876089398919180) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 114362497499206) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598041) (lf 3424613) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 9298185928430976794668) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 1022425976460066828) (lf 14430134467) (lf 14430134467)) (node (lf 16175177901) (lf 107762072190996) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 1116987274648551468) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 102259816349750) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584816600607743361050) (lf 1044959918455324698) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007157) (lf 118757591285786) (lf 2007157) (lf 2007157))) (node (node (lf 981886983751221386) (lf 117656804573262) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1423205656064065580) (lf 9150566947541339553850) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 12986944728738600517712) (lf 1859644) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 114852565098911132447113276) (lf 108863462883376) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517413499043) (lf 1144046255204073479) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 131956697071716) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 7305586271203111387150) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260721) (lf 127557845188696) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1646745) (lf 3375473) (lf 1646745) (lf 1646745)) (node (lf 16040468647) (lf 1144013269854765108) (lf 16040468647) (lf 16040468647)) (node (lf 119311441748167) (lf 1022431474152505358) (lf 119311441748167) (lf 119311441748167)) (node (lf 1958119) (lf 84672461881366) (lf 1958119) (lf 1958119))) (node (node (lf 14161207443) (lf 1026919677798285319) (lf 14161207443) (lf 14161207443)) (node (lf 1098977826827436180) (lf 15301640246) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1567320846489067610) (lf 10738229280) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8121147479) (lf 8117423164328507850784) (lf 8121147479) (lf 8121147479))) (node (node (lf 120957017686156) (lf 15033475168) (lf 120957017686156) (lf 120957017686156)) (node (lf 12752191648) (lf 15301640270) (lf 12752191648) (lf 12752191648)) (node (lf 1013430876934635680) (lf 1022438075651555408) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 9408965512754617893054) (lf 8191345261806441168952) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503515811) (lf 8412526040109193527340) (lf 15503515811) (lf 15503515811)) (node (lf 6241787979) (lf 9150566962934502342742) (lf 6241787979) (lf 6241787979)) (node (lf 136904835899593) (lf 8191075022739054264334) (lf 136904835899593) (lf 136904835899593)) (lf 3391803))))) (node (node (node (node (node (lf 155659) (lf 3244349) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 94563234922540) (lf 3825541159) (lf 3825541159)) (node (lf 7315628101) (lf 9371954913417183887446) (lf 7315628101) (lf 7315628101)) (node (lf 9150666052579048063144) (lf 96766553096206) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812045835) (lf 3359091) (lf 1812045835) (lf 1812045835)) (node (lf 12819161231) (lf 8412553066105004310580) (lf 12819161231) (lf 12819161231)) (node (lf 119311441649815) (lf 15234875406) (lf 119311441649815) (lf 119311441649815)) (node (lf 13577312605488510992432) (lf 8191075027137100775446) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 1135006071070359604) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 17046683702) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553499295962) (lf 1022418281489170468) (lf 138553499295962) (lf 138553499295962)) (node (lf 7986798679) (lf 108862389141536) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214780943) (lf 15301927012) (lf 2214780943) (lf 2214780943)) (node (lf 13356277955) (lf 17046683726) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 15235416144) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 12751192124) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 11543363628) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644899552838074382) (lf 8855464099248444571744) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958125) (lf 8191327224318187470862) (lf 1958125) (lf 1958125))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450129) (lf 138550545711156) (lf 1450129) (lf 1450129)) (node (lf 66526963769417) (lf 15234924564) (lf 66526963769417) (lf 66526963769417)) (node (lf 974965) (lf 107762206408726) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 126452897726518) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289616048152) (lf 1144046255204073526) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6376087631) (lf 1130525563401519142) (lf 6376087631) (lf 6376087631)) (node (lf 113643491687329514818043960) (lf 882795691481989156) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551960982613844508694) (lf 17046683655) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 56630687899719) (lf 1080990361923141710) (lf 56630687899719) (lf 56630687899719)) (node (lf 8707908163813707907236) (lf 78074720927756) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277077) (lf 114361960628286) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3473755) (lf 1171591) (lf 1171591)) (node (lf 26941055131685) (lf 9298122878036193493036) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429430928) (lf 9372081023002843512934) (lf 131956429430928) (lf 131956429430928)) (node (lf 8389533805) (lf 91269397528596) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 837764097751072812) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 9298185932829023305780) (lf 12148170899) (lf 12148170899)) (node (lf 1117012018962432152) (lf 15234940950) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056439) (lf 90170288537626) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 1026922978682372154) (lf 12416458905) (lf 12416458905)) (node (lf 1126004372998078634) (lf 126456320278586) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 1130525564609478712) (lf 1843297) (lf 1843297)) (node (lf 1040507) (lf 108862791794726) (lf 1040507) (lf 1040507))) (node (node (lf 11208532131) (lf 1135032459349426276) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 131956025983066) (lf 7047028807) (lf 7047028807)) (node (lf 9076843046387410583718) (lf 114358605185036) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309861) (lf 122059079008326) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253511) (lf 3424615) (lf 1253511) (lf 1253511)) (node (lf 792728653582860428) (lf 9372026947921477763116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 16845471756) (lf 1761367) (lf 1761367)) (node (lf 1957999) (lf 8191345242015231868948) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 98964972421172) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 1116994970222805046) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245001371) (lf 1022418281220735008) (lf 122610245001371) (lf 122610245001371)) (node (lf 8389566517) (lf 8191093047033168429088) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832328853) (lf 131950455947342) (lf 14832328853) (lf 14832328853)) (node (lf 8523341879) (lf 9371954898024021098554) (lf 8523341879) (lf 8523341879)) (node (lf 123710025212065) (lf 1044959921273897028) (lf 123710025212065) (lf 123710025212065)) (node (lf 2089087) (lf 122057602613296) (lf 2089087) (lf 2089087))) (node (node (lf 8412490009117514285188) (lf 1144050653250650119) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 136354877866086) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205487591464) (lf 5903651735997144842254) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1135001672419295276) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688330010636) (lf 8412724223781565628506) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 9150666052578913616040) (lf 7674701296663068655630) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 1071953479747289230) (lf 12080234548) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 135804653068439) (lf 1022407285298987028) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507192074417) (lf 96767089967126) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 810731505810817156) (lf 1144013269854748679) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 1117012562409111606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825498701915) (lf 1022425978070679588) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712130791) (lf 118757993938976) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375612431) (lf 16107217008) (lf 6375612431) (lf 6375612431)) (node (lf 14161600707) (lf 1135024762163740750) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1022439175700070488) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 999913472794427452) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3424599) (lf 172037) (lf 172037)) (node (lf 3959775267) (lf 1116987273641574444) (lf 3959775267) (lf 3959775267)) (node (lf 5436465169) (lf 9298240000213807661152) (lf 5436465169) (lf 5436465169)) (node (lf 1941675) (lf 122055320911886) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 9371909858729212428340) (lf 11879686289) (lf 11879686289)) (node (lf 103972048137830297584074776) (lf 1022407285433204758) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 974947) (lf 114359276273686) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 138547391594550) (lf 3825410069) (lf 3825410069)) (node (lf 16711622825) (lf 12482887738) (lf 16711622825) (lf 16711622825)) (node (lf 8523604055) (lf 124806381404208) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238745) (lf 104464611000356) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6509830161) (lf 1135024762902249558) (lf 6509830161) (lf 6509830161)) (node (lf 118210990497987) (lf 1135043453861691470) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273252903) (lf 82472767504396) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211543) (lf 122058542137406) (lf 3211543) (lf 3211543)))) (node (node (node (lf 139271) (lf 3318163) (lf 139271) (lf 139271)) (node (lf 33538393350181) (lf 8855419034664868462636) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107619411) (lf 1022401787203895308) (lf 6107619411) (lf 6107619411)) (node (lf 893029) (lf 101165002326036) (lf 893029) (lf 893029))) (node (node (lf 9731956877) (lf 11543085063) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 9298194940028278063156) (lf 1482805) (lf 1482805)) (node (lf 52233044189211) (lf 1022413882771505178) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056419) (lf 999883785980313626) (lf 2056419) (lf 2056419))) (node (node (lf 3959644179) (lf 1080966174210916410) (lf 3959644179) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 139650460008506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 124807320944700) (lf 53332690018385) (lf 53332690018385)) (node (lf 2089211) (lf 122056931524646) (lf 2089211) (lf 2089211))) (node (node (lf 8338730055520019054755) (lf 1080990363466727526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 125359358771296) (lf 5973352521) (lf 5973352521)) (node (lf 66527500755045) (lf 127552744914956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326247) (lf 8191345275000580702288) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253509) (lf 3178857) (lf 1253509) (lf 1253509)) (node (lf 1062944631225090188) (lf 837768490630168628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775720983) (lf 1022405085873045518) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523735143) (lf 127553281785876) (lf 8523735143) (lf 8523735143))) (node (node (lf 5570256915) (lf 98965106835508) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025317) (lf 123151745400886) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224362949183415074970) (lf 1022425977802244128) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16712114357) (lf 96767761055776) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832377997) (lf 139647037456462) (lf 14832377997) (lf 14832377997)) (node (lf 17114325179) (lf 9372026955618059157562) (lf 17114325179) (lf 17114325179)) (node (lf 123709890961617) (lf 1022435875957178438) (lf 123709890961617) (lf 123709890961617)) (node (lf 14093884496544365527102) (lf 104465953177656) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1368103) (lf 810742494550982700) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 138554572243056) (lf 614467) (lf 614467)) (node (lf 128108608659625) (lf 8117261024846317568014) (lf 128108608659625) (lf 128108608659625)) (lf 3522871)))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 7896044227642150830124) (lf 11342766245) (lf 11342766245)) (node (lf 52232238784583) (lf 8855464095949909688410) (lf 52232238784583) (lf 52232238784583)) (node (lf 892971) (lf 7674728318260832927758) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 1144013269854961716) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 124804502355988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507057660081) (lf 999881586957058070) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838921751) (lf 9060335670) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 1117015860944044086) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 16845668388) (lf 6510338135) (lf 6510338135)) (node (lf 16577781975) (lf 127554087092256) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375563287) (lf 16643981319) (lf 6375563287) (lf 6375563287)) (node (lf 6778593349) (lf 1117012562409111630) (lf 6778593349) (lf 6778593349)) (node (lf 107598678076771388835266596) (lf 1022439175968505948) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 14764703804) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3211609) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 119858310889516) (lf 12550774955) (lf 12550774955)) (node (lf 7583965201) (lf 9371981942711529554020) (lf 7583965201) (lf 7583965201)) (node (lf 1958059) (lf 84672327663636) (lf 1958059) (lf 1958059))) (node (node (lf 79174434898054) (lf 3506559) (lf 79174434898054) (lf 79174434898054)) (node (lf 16174686353) (lf 9298140896832749518900) (lf 16174686353) (lf 16174686353)) (node (lf 123709622509721) (lf 124804636573718) (lf 123709622509721) (lf 123709622509721)) (node (lf 811059) (lf 122055857782806) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 139647037456438) (lf 5973155865) (lf 5973155865)) (node (lf 33539064422427) (lf 1080966172667134010) (lf 33539064422427) (lf 33539064422427)) (node (lf 140202833862871) (lf 1022435874480783408) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531563521933528) (lf 118758262374436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1319057) (lf 1035951068658057312) (lf 1319057) (lf 1319057)) (node (lf 1035937878814244998) (lf 125358687682646) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777095) (lf 8191147079233580695564) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490079) (lf 118760409858116) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335889) (lf 3514795) (lf 335889) (lf 335889)) (node (lf 59927477723173) (lf 8855446056262632734764) (lf 59927477723173) (lf 59927477723173)) (node (lf 6107586579) (lf 1022413881831981068) (lf 6107586579) (lf 6107586579)) (node (lf 892973) (lf 8191210134026410508308) (lf 892973) (lf 892973))) (node (node (lf 10805715085) (lf 1035922481221517356) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 9372026952319524274228) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961290) (lf 1022431474957811738) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1859763) (lf 7969930273233320935450) (lf 1859763) (lf 1859763))) (node (node (lf 12550627467) (lf 1144016568860000314) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810925) (lf 9371909862027747311674) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555800609) (lf 124809065988156) (lf 53332555800609) (lf 53332555800609)) (node (lf 14020088513050675347548) (lf 11811651632) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274378863047984037892) (lf 1144040758115811430) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 138553498501216) (lf 14027399367) (lf 14027399367)) (node (lf 66527500754985) (lf 5903633721598635327502) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522861) (lf 8191345279398627213400) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384593) (lf 3457387) (lf 1384593) (lf 1384593)) (node (lf 11879669903) (lf 1008905279020384308) (lf 11879669903) (lf 11879669903)) (node (lf 103367511432038939215151126) (lf 124804099702798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114734831) (lf 7674539171474529533974) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161191059) (lf 963869285364187188) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319140) (lf 14362001462) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057755) (lf 1022439171941974048) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023543) (lf 999887084515196960) (lf 2023543) (lf 2023543))) (node (node (lf 120957017735316) (lf 14630821978) (lf 120957017735316) (lf 120957017735316)) (node (lf 12416589985) (lf 14362001486) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976714764448) (lf 15235334214) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555360443678910) (lf 8191291218610912624696) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88859811120682653817520134) (lf 7896017206044386557996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 139654889193596) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803301) (lf 7231844330904412749838) (lf 136905372803301) (lf 136905372803301)) (lf 3277113)))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 8855274919476792344620) (lf 11879653541) (lf 11879653541)) (node (lf 52232104501263) (lf 9298239996915272777818) (lf 52232104501263) (lf 52232104501263)) (node (lf 811083) (lf 7969930266636251168782) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 1450157) (lf 125356405981236) (lf 1450157) (lf 1450157)) (node (lf 1777753) (lf 1022435872601735188) (lf 1777753) (lf 1777753)) (node (lf 8892402629997261095088) (lf 8117423158830949711894) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117657945956486) (lf 119855827861558) (lf 117657945956486) (lf 117657945956486)) (node (lf 66524279136297) (lf 1144039658134208566) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232909938767) (lf 1022424878693253158) (lf 52232909938767) (lf 52232909938767)) (node (lf 66527500640313) (lf 7010591500505180471332) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228046863) (lf 16912449543) (lf 4228046863) (lf 4228046863)) (node (lf 125357547602052) (lf 1117015860944044110) (lf 125357547602052) (lf 125357547602052)) (node (lf 134705812644005) (lf 15235530846) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162383) (lf 8191246185913173721150) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122887) (lf 3342681) (lf 122887) (lf 122887)) (node (lf 1400971) (lf 131952938975276) (lf 1400971) (lf 1400971)) (node (lf 132506252353681) (lf 9298240003512342544486) (lf 132506252353681) (lf 132506252353681)) (node (lf 1663147) (lf 7010501419716539875348) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 810742499852582956) (lf 3288473615) (lf 3288473615)) (node (lf 3959873587) (lf 9371954894725486215220) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930329) (lf 1022438071759241238) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056437) (lf 7674566195271317061658) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 12483338298) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 117660227125306) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1144037465621479638) (lf 15235153968) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121531562716496056) (lf 96768163708966) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15100813457) (lf 1080989263955099748) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 139652339056726) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 9395732492) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244321) (lf 8191327255104513048646) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598057) (lf 3457381) (lf 598057) (lf 598057)) (node (lf 97318390292621) (lf 9371972904725949218860) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 1022431474018287628) (lf 14430134419) (lf 14430134419)) (node (lf 16980484325) (lf 108861583835156) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027071633) (lf 1135001673023848492) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 12482723894) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825607806998102042) (lf 15234973722) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389599349) (lf 8191345245313766752282) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805797013) (lf 119855827861582) (lf 10805797013) (lf 10805797013)) (node (lf 1564735) (lf 9298140900131284402234) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600452128) (lf 2056252) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1139548161054703836) (lf 114361021104176) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125905692565667) (lf 1144046255808168048) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270277) (lf 136354743648356) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738601) (lf 7674521152677973508110) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309873) (lf 122060555403356) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646761) (lf 3408241) (lf 1646761) (lf 1646761)) (node (lf 12819243151) (lf 102266661453876) (lf 12819243151) (lf 12819243151)) (node (lf 119311441748119) (lf 1022435872199081998) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089199) (lf 7010483406417541988374) (lf 2089199) (lf 2089199))) (node (node (lf 12013756563) (lf 1026919680147488820) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296204436) (lf 15435874358) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 139103322218715) (lf 15235022880) (lf 139103322218715) (lf 139103322218715)) (node (lf 8121147447) (lf 8191210140623480274976) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214813719) (lf 15033491552) (lf 2214813719) (lf 2214813719)) (node (lf 12752126112) (lf 15435874382) (lf 12752126112) (lf 12752126112)) (node (lf 827491) (lf 999913473130086480) (lf 827491) (lf 827491)) (node (lf 3162371) (lf 120958627840056) (lf 3162371) (lf 3162371))) (node (node (lf 1035920284480454790) (lf 8855247897879028072492) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5033730061) (lf 9298140915524447191126) (lf 5033730061) (lf 5033730061)) (node (lf 136904835899561) (lf 87970459942926) (lf 136904835899561) (lf 136904835899561)) (lf 3440955))))))
set_option maxRecDepth 524288 in
private def p31872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4454897c6a101be0e0a46ac355006e44b446a8081222a06dc1c1512d8c7a0ac41c1816b04d927f647f8ac711f60d54040911513fa02ac136512b8da61b1c3a986bf225217dc6af83310e7635340a4814505f232a416d8ac7150e0e0c1aa82b113f944a636386bf0e6e052c39c4a1d86ae2872893c53b1b4144964a389452229448e3e0878ca24340343f447918f22041443d87a6a0e70184839883aa23f0acc04047c3911e1f0a88ec0d50101446e0a58080a2330aa41c051178a4a2e3a88ac2b7056a0202889c22d06aa0cf2888c2a3221f19e4148510d867a201426f4239a17613bc320846308c208e411a802aa17b1d3c33f90bca2171d2415f815120361364402c805101a212a884c74f0e2619ec3bb50d98e960d8c86350b18e1642c243ad0d90eed20be44b882e888f111c43a50998c4a1a1484c8872a1c319b4216862521c21082883c857105144160708080a20720344025101853e0a3287fc29f052121a64428868a10f1d2c1b19086a1fb1d2c15f8361067143ee45687fb0ed71d1c3b586b3067143e61b28338a1ef40cc44f50f58d0e0a5c14650f3889e142c26b50f18e96054428884daa1df0ea46bb50ed9146214a875c15b069543a60ad8ffc904322bc41045b58b0216d2873c7010cde1da285dc6390daa13ba858c1170629409e1d485b09fd3034c05b47618cb61d827f3c3e1010121d6421887521750d363a98fe7069a3fa416482cb21611d8e3a987630eca1b1481350e5a0e601827f3c7530c7e09041218fe6a1c71efc3fac88f0fe9438643a88a31045437e41e87f9909e1fe286ec44f08ed436e2dd860a8f1319ac3c450d98d9a0d1a86bc66b0ed1435633c86a090ef21dc31250d38cee1dd2868c4ff0ec61b0c27450cf8e2a1dd2857c7530db20b2416590af09e11e163c288a0a14b10b434450978e920fc4329909686971d4c11e83690695215611e86408f131d2442a8789214921063a9823d06de19fc1a386cd0ef91e2642087690f121a9c44f8756a19b22bc42050a58e92136c26c861b21491dbe3a3876ea19719cc3b750c98cee1dea863c7050ed921563a288ad11621e243c2889f1086431a3c3c78710a941d60309075064d431e26d84d90c2a1aac3ab50c581f2048285fc66b207913163a9834a8983195485f87688937130403e84c4892b126c3658494a1874244860c7470e0219bc3b550bfa1221d6a85ec36f0eed42ee26b86b50c49420e2089083103a1ad43c488730c4942e63ae8625113e22bc43948498f0e212285bc753069942d632984f9204314943a390b50eae227c3c48841115a408285ac52507e619cc3a386a70d561da485584d6a167228c42150b187ee42be1fa802aa15b10b420850ab888e210a854c66304d1429e84788b2a14b1ac43b450a38b16163401550a18e0614ac3b4509f914e207e442881ea13b2284451887ea1373fb443e5099915e21f284bc8b10f0a210c4568789113e13e43ab86ab09ad425633590938e8e1daa848d07f1159423e44b8866a11b18dc3138268a11718dc31983469ff33fe431245b5875216d2418c869110a20c2844c625108e221443b5087857e0ce2842c13f02351da63a38768a107135c2088841115e2072840c84120ff22bc44f507d8cfa07fa83dc0f1021d41e633e904ca0ef0c9403090758fee41ce43d879085ff00e410b81c703d10bd617a86c505fd41c622d84ea81eb03dc07a86daa0df0b0c1a3448387ae111223dc47b09061b6a836c0370286020282ec5bb07b64172835c1c703cd41960269064a0d30d5480150678432085c1345065871a0ed282cc23320b14176025905ca0c7012c10d8080a0c3084419140018012000410681d4a0bf22743ec505d83fe00a41dc505b87ae112282cc67d051d415e02683db0101415678b86831e19414e1b88eeea0a305ac17e504f86e60ddc7ac47c1913a1f0200ac04b0029413610b804b038e07fa00ac1ff002a020240bc89b102d412e3a7870d208d41263a287fb10061e243c3889f1092136426d86ab0c2a1d72823c67f06da1dda822c23704de05a41a650438e9a197c3788760a0831d3428286eb0ec540fe1978331010140f63a3870506ce1dc281dc3e5010140e681c875d113e1e243fd88870672188435d50398c26185c35d8339206f222c44b87fea06b01d42615033915e1fea818c747057e1c141a0900f0ed540be2388420a05b40642ae44478f0a22c2220c44100f2111a815c42b07da10427f2cfe509e13ff63a98ffca053198c13650078afe1ba43289006a04f18bc1a3502585860bf2811c5870b4540863a3867307e61da435884d6a03f0cb417c501d8dd61d342818762a03705441a050199fda214280bc117034d405637590138e9a1d8a808c6e70caa0d5c3ac500b8e8e4042801c74720161e2444f90030ffa1e1445890118eda1dbc35386110eb1400e19d86ad2005403e458900d91461ff2805c7470ff622b419d86b30ed940263a68760a00f074c2cb500588561572801c33d0c2e1d62800c753068d3ffe3a3884110861e243c2889f11621d5c30887689ffb08dc1a54ffb8c4a22c47fcc8a310e93fde36f86530eb13fd615f833e9fe70b240ff4ff1870e0f54376839c9fdf1d240a8833c9fdb22bc4564feb8f0e22da7f4c4ef0db20d327f3c4ef1fcb1184231802a8c0f144c1f683a908411816302807f0c0d) (ReplayFast.packedGroup 6 0x3db2812c0370072325c68482dd1a8127ae01b80390dde40924e9c5f10e1e1d0a4e3c5f10cea1a724a9c75920fe43ea413c885104d24be2908768920f13840ae48df8d9e17c44e985cb0076168c4e38037007219e46bc88df0552412c4f5905f120e19bc38087470ca215fc374859510b222bc3fd8863125e16cc0f7828d045608f44a982bd06a243e282fc0370072074c4835037859a1b6a497c369125e254c1168351210d408601b80391a8d36861708d9d90be22143f24d79806a00e46b5c2a3046609aa3e9c85d112e1f4a483c9071a8f0cb417a4cdb8c6e1a82664d0370d75320e0e98d0898cf16446d1491f840634a2433c6770eed20c645787fb06711d0e33a85c28da71c4425a87368d9f19e4154869c8b47161c2d1463d90ce225c41245a38dda17dc2d14123824600d401c86cf0da618f4418869904d617c44ce864f0afe1d443a787430ea61b9448f49fd910a217a418c123006a00ec418491f927e23344d2898b12ee0d54116866f07e213e485c48319b1235ac2018c668f2f19bc2d8478f911e1e3c03046d180c2448c0ea46c790ba225c4524633827a0202091c6d30d9e048c3cb86d10c661a844fe87510e9e1b1c35f82b7222a40fc39d84bb097e320a3d6c89b0f591ff625f80808da319342f885cb0afe011c02687fd0e6a20c448f86d09113228c44486ba923f36246bc841919111b463688049009a1b1c24c895d1b2a11c46bc4831809233223fec0490ea21d3c36386bf0e761ff46648831060e3532418c04b1a591ff624f8937123e249c48b866f0a4a1ff425a891b089e0ea441847fd926e248427b90208f2f1b4c36789fd0f2e1b1c35f8cdb0e761a643fe903e8f231e440304d3b9a4e041467cc8370f4722743d1479793fa1b4c06d843f19f10a763cb905f0539286e1a98a1a9a63280c1a98a249a4f0f2c2584cf98b1e33e463348399072223c685c7bf036133e63a883a10a0e35ac2048d9c99b7163c3a88cdb01b610fc1d085071b3a35ac2048c6699b71a64301863d0c66336c4f68ac699b7336c3fec633008e18f43fe4cdb8ea21d3c04084bb190714ec6d0874f1906330e661850b0a1a143c5c84cc399862e8c28f8c06998714842928b8a99071d443a78c83182a2fe65c9852b17f1320e3a8874f07762e26600851317350eee28a85191711048e36785f10c0627f431982a90d420eec0914447979613d45eb41238d8e1afc39d86330c7a1d3c3a889ed158e111c368875302460a3c0ff8029004200941db815d0a82421464141238d8e1afc39d8ac70ea21d3c340871901aa0a1c04081230976052409f853f1a62351c69d8cc319f2349c10880c9060e0a6c19287f50fb5320e641849d1a61320e3a8874f0a82320c661819319b52b1e25f8a23887e02024f6c0470ffb012c14744478d8e1afc39d8d6106be111c3fe808102920e023fec35f01be0e021ddc63305521a844fe83bb088e0d7c31e86330522035481f44478e9e1d4c4f6895506c624ca1ddc6cf0e6a18cc15486a10be2180c2e586d30b1e27f431e832d06620eec223903f003607a413444478c661a8431e80db04d90eee2c781ed07761d4c4aa88e11a1624221ddc58f03da15fc3a787430da21b1c040843f14460eec8418447022244b43fe8adb158e2b3a896ca61158e29b2841c7510e9e420c3fe8a5314da149451847fd9a161ff2841c7510e9e2b6c55b8d178a4a2a52511c6d10d8e420c08884470a12124c6984447862e1d3c3a18753144619443fe8d0b15b62b3c38084469a170d440e98d0a8ffb1d4c54581d31a2d111e895822d0e9e1d0c223830f0fd21fbc451880d0ffa22e419c835115b619bc3b844478ea21d3c3a18b11165a2c64337877109ea0fc4223512b857a0afc53d4a23944629845078a6d0e0a0afc337877122530c3c4599127912e1faa841c7510e9e1b443639082a22f1ba4445c89711161aea841c4991a62449a6d2c88f10711e7e44d879e9a631d443a78c29943a308c5d8851f18192b1e380866f0932125c28483a30ee2429c2d848318e0e11d441885b094bb22743cb4a1d943a148488b4a1d97fe14ac5cc48d58292037404046cf8da627f436786c70c661afc34e869b0e7244a411280e111aa29740409063009a170c50e89d491ab235452ec0390076369468b85911ad5252e1aa8353117d235607086bf0d8e1ce411291290e9e1b3c31987530102418c00d804d0b860cb4158837111aa28744a589d91206249c46c81d306a60d8c7924a1d9b4a34b42d78d788da727f436786c70c661afc89586d30bee1a7434d85a30e72169411280e10076020400d88d5844a0cb415881e48da727f431986d311aa0894301869c93fb1b1c31986bf0c021a6c47fc3e30e6d2356369912b13fa23543a98d5f056e23fa4fec6d3225618f431987530d421a742f88a5d1abe23fc06d826d065a27f450e8a8693fb0d4c4fe48ff865a23fc81f894506a623ea47fc94706a623fa52ec4290ea21d3c3a1863d0ea630f460c8b69138e272461a8081065a19bc06d843f158e09b46148ba514ba07b428783f309ea195c11683511a16420c1288d30a24b037c04046d3a2561b1c35f87390c06180436948d5938e272488a46d39a9a357c46a86d306a20d4c16d8a5d225a32a246ac6330ea6251c4a29125225e0202369c6d30c7a18cc35f89fd05f200dc46a89c90102)) (q (ReplayFast.packedGroup 6 0x1d1426048af8ea64112451c745207122761168df6913710f4563489786c2442a44ac7511fc9223e3839026911b1d4486848758e9e21d2443c74b203522161b190308c0f19c430348838b02240243dc6cb21f11e5e2c0879690f319746b548778e96444a438c74921e5218e3a390c690b70dcc829433d8e960cf22c9c57f0b2516c62c085b083af00c40eb41d9806207620eac03103a90e660198398814f00b4053411980820462083c02f020d02d601f80b483eb010c0fa41f7808607da0f9c04303e507ee02181fa821300bc08441db8062076a0fcc04303f104160178104875b01141d643ab808a0eaa3b6c7470ed916ce2c085b290af228c42d4793915e1e4a409c8af10c51f9e45787e6901b21ec40947cb90f61f2a3e2c87b0f891e6e43d879a8fbb21ec3ee4781911e1e023d2c88f0f491fbe40687ee8faf20343eb47b9901a1ee2419c85710651ede42b87b690bb221443b484f910a220a41fc89711291f8e44b87e2902b225c42e480b90162052415c80b107d206e405881a9023213c4384809909e20223efc84f0fbd1f3642787cc8f8f213c3e347c9913a204222cc89b08b11dfe44d877e8f2b226c3e446bb911a1aea3c9c8870d75189643c862488b320ac22c40618f2a01823c6c79300c11e2e3c680608f071e2c030400f8f06003a3c0c781001d42a6294836502a20cec35c8747067a188c359861d0ee2210e45888a31086137a850c74721950ce63a5833886831d2c1a0433b8e960cea19fc74b067d1d5e3a287568ebb1d143ae475b8e8a1d6a7fbc7451fed1dc63a3877089b71d2426d44df8e92137a26bc74909ad13663a484d889bb1d2426e45958afe16522cbc57f0b2d0e36026838c91a7011c469508580924212433c74f10cd3fa60238fe88e8716243a141238e9a048a83ec233222141ee3a790c88ec31d343b050718e9e434a837c74f219d41ae025907ca0bb00dc83d5047846e42a2808c04921893fd633990a09fe71d448384ff18ea641ba7f7c21720d53fae10e905c9f3f1d3c82341ff809607fa1dcc04d07710ef602683bc876f01341db43b5809a0ed23bcc74f0ef11dde3a787768ef71d3c3bd47758e9e1dd23bec74f0ef9079e01c81e689db1d4427644eb8ea213aa1a7c753069d13c63a884f089d31d4427444ef8ea213ba0e7c58d039d0e4e2c583928b9316242e4411d80920472090c0490241047e024811e816f011c05b40ad806a02b2087c037021d046e024811a8b4b161c2d245a98b0e16a22e3c5890b8d17162c485c48b8716242e145c18b1217020f2c03903c907b601c81ec83d300e40f441eb807207aa1cdc03b07350e7e01d839e873b00ec1ce43a180760e821a4c75306913b263a290108b4f161c2d345ab8b0e16aa3b2c74d0ec91d7e3a6875e91c7011c47148c58e8a23123acc0390eb1168e32c85a29d7b1d4485d4e8180763fc26fbc35502a241247f74db584a6093c6da4d7987523f223bfc77f001d351e0c08e068137026c3204d3b9d923bb40c08e04939738c40c08ee49367128c75849579ed23d8438f8f52929718ec12182410db6252622e845f0055249677c8f910ab63e4a48ec63b1239248e09880331a75247631c80a12145244e0be8177012202b2480c66f0b6523a63a3867308461dc4414cfeb1051238e06a88d2871b0e341db48df8d821b2439b48d3813602da462c7490e962d7a45fc3450c8122b632881d304b10e3e1c78873809a125242fc3ed0856108a418c5190a2a2e3a3a0c7fd0e810e3e3888495092e0e3c1db47fd8a32143c5cc474197421494609473f8e7e1af43a047fb8afa1f9625e87fc8fa33b9c71d82dd1de11d66034801b03d113467098fa508323e7a20ecdf71d02064c75e43479d823a140c98dfa80c7048c038803900c600dc46f86cf0be20d1c20e8d471295107601b80391a8e048c03880630d9e17c41a3904b11be00ec2d187590caa10744a288fb124626ec4e5822d0dce0d8c462441d80da01c403786cf0be201cc00a8063055219e41a385cb2096234c146822b0c7e10743f284d111ce0d8c45f44d18dca15fc32a874503a60af441885950fa20d8c42e88af124a225c3fd88870e02229419f86bb0eba0534268844d09e613bc48e47e58dca15fc32a8745126a24344eb82bb0e12074c2ca87d110ba22bc44b87fb110e22947fa86bb0eba0534268844d09e613bc4d9441d8dca15fc32a86790e8a23a44a489571226074c380866f057616543e8893910be22bc442886310e622b43f287970b661894170841d06061dc2469c6e50caa1b3c2f885cb0cf2412c3a2835f11a61b942bf865511d225244ab891303a619bc2ca893910b214c445788ad2079235e7f68858917f19543a286e5117e234e1168831121a2404462c66f12a520c611681d3057a20c43e848bf807243b44744759824601c403186cf0be20d1c6bc88df0076168c46b88d30c9a22fc373904b11c623143a2875906ca430a1a3c2a90cf208f41b4828d1fe60d1a876c1d31e5d228687688a0a247172c34e494b806a00e46b5894b11d20d5c46249538e8a254a87dc12f20ed43e6361847f0e751f862bf88590fc2165417085cb062e1ce285ec6e50c9a42e63a2875893a716244e947eb822e225c3f5830e8fa315fc42c87d10b2a09642e582970d39420e38690bca0ff1f943eac8850fa9417e7958e5505ba) (ReplayFast.packedGroup 6 0x1cd4307527b8262039c2388118a4f316641ce5259819e496293bc5a1073949d607f86daa4e7039c0825271839207a2937c56f098549b62cf81e88f8f017402c805f03aa1f1c3d4879d24d7041c00380a6a4d303a40825267891a0ed2932c7a30209498e3e387a8816b021405a5261811e033c05b476b8e96498442e8801116a1daa930c6af0d6e497e849925da01e0ce292dc21f03d13f9e01d8fe6a4b3023c0565257907e1c8a7ffc5211ffd495637486e11549494e2278bcaa4a3184484946b38d660ce2720c02f006600c47204d239ade348c2d78d90a49f252424b524d8e02430485387969bef0f546fb524b907e22ca924c1c303a9491e13081e6a48b0d9c3829204a0331dbc80c855e8d771aec270834aa3ef08dc91491e58d8a42da60fc13b023d1ebe08387a30f5d1aee8f286bb183e14142a04c1fa3ee307a6fac1931be9490e37982c3201218bc85b46bba36a1aec270924186d648fe1a484c50d9a18dc3bb523d8f361e9a91cd0e5247148ee37c876ca47320ec25652379772128c5f652358ca61d6a919c0f9023948c615d830ea45f22dc454922d8ede1db430886a70ead48ae18b921d822e0c3a59bc42b166d482637c9204a3cb479490e9208a437212c4249103116e486a914c66320114876282921ca44f07442ca522583a61ba42ca522386ce218a910c6230681487e8068886a43b13342a0521b86ca1dbc3b6861d0d660d0290cc6b30ee148262669208a3cb13348f28505099a47028dac36b236746cc8da9008a42f1bec44552158de64022909c23304d948461198290a41f08cc320520d82a20cfa905c1d305c13fc608b8bb8952710ac549494b8586252c7f851dd857e0d848ee5209a3ee2fba903d0ab09b547de8fb8bc6a40b1d5c848876ca4070cb4900c29f070547fe8fe8b00a3ef2c048fb91fd86ce1c1484b876ca3f712d48f551f98dea408a8fbd1f717e1475e373865523ad422e3bc877b0d9a422a8fbd1e5227147d6047802aa3e719fc3ba51f18e1e17228f7c70f23c547968f28bc6a3db0a7c1bf51eb8e22478a8f2c6bb1602479427983f117e22e0460588b12166136c0a88b48a3cb1aec27991e4a3d30a7c8f3c36906fd472e1b491caa3cb0fc45c08b0117e2302c45890b309b630fe0a6834a981719cc81e46bb8a0e13cc58085370d76307c6058bab022e1c2c22783f309ae2114893882f08f20e8c1d48c3f0e26442433d85c906be0dac0f78b6d057e0c5235dc6bb178d302638691e28d7746f43a284f3160246c48258c09238a1aea44bc2bf112d46c61b591b08d771aec5a44c098e161bfc60451e38dde0cb439d51e18272046a8efc2c3216d47764258849220622dc443861d2079476e0f185a4a3b31c144228849111622dc30c903ca3af0d5c3ae51d585860d228e9c36116dd474608b84a308ed473e22c8782a39b0d8415f81510682188c87851cb847a3fc28e4c22d06aa43f235dc151057e1aea8e3c121202203ec1a451c58dbe2fb28e1c2bf216147067cf87150a79225e15d8a888d77225c26c86210d75407e377901ea37f18fc13651bd889e2ee286ec1170e1643728ddc2bf067546e6824833aa36f04fc08f4ea3822e3a8a8dac6270c5e21d28d9c6bd0d8a422c3bb51b18cfe08f443a5081a102136a8d7c241200146b603a844aa3570b0c17c51a98276046a8cec51d0ce64284215919d10bd469e3d1878aa34b078c33085aaa34701d426551a18cc61d7a8cfc237200146760c6855ea337212445b876c9fff1be436f8ffea33322c43c28756a32f19343728756a32b14042bb51878e1e461a8c9c38b07354646389867b0ee9463e1b4914c9fff3ffc26b86150c361d5c8488768a31b172c39b518b80420b328c4c5cb074617028c3c5eb230510be05883ed085e108a8c2d0912171460e33e85c0869b056c1a65181870e0ed2869c4fb222610ac86988a8a2ff0f9c2e0517d837215f28bdcf0d1e0e10646ff517986da44228bbd0b309ad45d60dd857aa2e7197c378875ea2e30f641ed8736a2df204c448516d91621e14889516b865a1cfa8b4c8b1216643428b3c31705ed1aee42486baa293197c8a451658dd643141f3873aa2c703c408d51618f0a224a8afc0f922bb04f408d515b84521822883c6e10b9e1c8a435c237216d20ce1f9844f10ca21ac85991071066137c213819308f145661488293047607fa8abc475105e21128aac7df0f19453e8a784daa2a70af419d51518f1a1f7c14d514fa1021d728a6c23d2001452e08c87ad0f0545263789022a0371c4403d84bb0e7e406c39d5147812e3fa28a2c097016d450e33f91418e1a1dd289fc2a7054a0202438c4f507e221c289ec67f20dd44ee27a90cea2730db489bc67f0ef544d6378865f226144ce15e8340a263140c3af512f91621e14896c6df222713ec888c6530ead443638a8f9e8c0f10ac303510b8dbe43e632984f921a242043ab50f3904e211a870c1810abd434e3c3855ca1a3113c27c90cf87e2135a865cee302fe3ada864cdff0312379283bc21120ed431e10f81eca18b1bac39c50c3844e182285dc3f309ad0abe15782ab0101414e013811aa08b03e408d503987e2136a22fc4950926117c08d50318a66409e22d84e8a0371bb43044fe5844e18326fbc387077135ae3bf87828fc31ba43f042398ea208e2563c74b221924061f690e08983))) (q (q (ReplayFast.packedGroup 6 0x325c16c8c8ea4d70b6c16e8d08841f083c1048d049a1b00cc0188d0c9acb0f441e68d648da3070c3684ca399461e2a6c7c0c30196317a69ec78f0f161e6468cc7a324d5328e3d18108974f2e9c6514cf785da4c7a639c043007e31ca64ecc9d1a7a08146944c9d8426082468c4c9b87b24c4a648cc9119e633dc2a78cf0992332446bd85511b0132462ad85531b1d2e9e2c48ca5193a324c64886831936105c2d78ba6a657326c2388c8aa65303a4491532790ba200419f52b58c8a4ad2992c5870b122fb4991cbdf0b9a2f9a569c5cd15a54c8605d90e4a63f161c2c68fea985b4c7c61285d918594c7e2e785d5184d33b62c88ceca63b01140208cb8a6371b2436a85890b160edc24c53199b46364c38f8d4aa5534c6467a92a919e54c6698c855b0ab2362a98ccd7d0aae35ea98bc62309b94c562c3858d044607a2159c2b30d414c4e2c4858b09020ee2988ca5d014d4c3e6c98d870ab633fa156c2ad04521a72986c30719594aa62aa8cf09d0300dc74052958b0e162403580690c11476e0ff828ca2ab455414c51af85fe0a328b8c0db088523fe36486c107ca23fa86fc6c90d8245c286dc7950f0541ce2988b8a9fd708840f44d738dd216441704bf98ece330c5fc4cc19ae6363c2388cc09d0303cc04890a29bef161c2c4807d00f618224f3c3e50d324a5247ec15902aa00aa45ec66b0df2424a2dfc6f523b5001602080051bc9167683984aa89230c9486f84ac8917189c317829085e71984811405187b2131a002c48b008a387424884871c5216fc0028e191d0225a437a859d11fa38c2002c2f31baa16fc0228e1d0922121c714848d1c5e119c24580431c0a22f402888f513ce00142c782ff1c02164416e8e311c121cc495449e7809215442a78dff1c4a04ec06f808120c6085c70482dd1c01014671784670006014402982cf020e1eac41584ab0a8e15442a78dff1c4a270606f844285e716fc0228e1d0922121c714848b0086381482e82f305e21bbc37a8e011c1225a470c89c11c62087486d49c18e3e16444e04969870e0e722dfc0451c3a12442438e29091a38bc23380431c0a0ec41ed83d707aa41347188e251c3238042a78591000b0014028805309560e642dec80d10751246248807d023d12462488e29008a38740218e051fd638c42de811d027a382439f85be8b7b122c0228e1d004e00941dc85bd11fa1bd41ce8e19132e261438f85911c120bbc70048fd808638149548e090b7f1c7c4cb45bd808a38740218e050b7a1af43778e810dda46bc70c930d1c0112460228e1d008638147f58e31091604fc1ec811d098e03c43778e810e661bb46ea8e191c120bfc70082dd0b2223f2245c0431c0a011470e8c89190e122c09f848707b2047401380fd0b7e0ee2245c0431c0a011470e8c89190e37dc24584910db603f40e6896903fe01ec08d4969808a38742468e2f190e322424880fd1c52010c70285bb2612464471889690e3e4574704496993ce14c44b44df7808638140228e1d1bee16fc6438c8901fa04826fbc0431c0a011470e8df71c3241347f58e010b5238c4986c59113094c2e10d81fea61316ec2df8736a0bb04e482e5307838e07922e3c219044e171a8d7c1e905fe088c2e150af859246ba2c9c6e10b253d5606f80e106fd36f66de8f2904a23d52408c8110f51090e36c90ae848318fc120824311294c1622784dea6071a8c1bb873ea60340fc04086030e7d4bfe158869ca5fb1c1484952bba576224297dc65b24294be68c287688d4b4454351c6a50c4e1a8a447c581111d4bde3758760a2c31d5c8b08720a1c310c41f9866d0c8e13dc3ab88a7113e22a441390cd0f0e108c87084da8efb14e43be52f5827a047a409c813113d4bce453884f0d0942be27883f7215d24be381892e9a171e3c68552f18cc209b2977c3ed08414bb62ec8720a5d7054473e52e9a20622e484952e78a663fca3ecc0c50532029c52e87d8a2df1c848b785b0a5cb1c5c2e052e38cee41ba3bac5350ee94b8611181eca5bf0f841d052dd87c20e7296dc82708414b661ca840aa5af11047e852d58d5a1a9c35586dd224e20bc1878477062e127c39d52d38cd6192421a8684a5a308b419c52cf8b964b3614b8686a56b19ac37c85d9256a424a80bc367202d459e45a88b313fa20fc2ca872303a2459a965c6cd05ed4af695e88b4a593078c330826890af215c43f5257a4ae22ca963c3e508914b162ec859525861c8a2c9c5d90b254b0e42b8892a44f27f491352c19fda424a95fc2c702160be295ec84f0d0d4aee7f68768a5731b9c1a990b8a56f426c3b451db8cc2476a4a5c75312954ad684d86848e5f28e451b84f71485018e301806301011ca639787290db5075616e81d4a567047407ec0fd01f61b6a8f8c60923e2183a958c107255f0c8c956c7f90f514aae2d781f4a55304f410d8332a54f206c3e752a58f2a07ca2dbc5b7076d1a4e061802d0082039c3c8468d8d261a3432052a380be016c02b8839907212aa950c6590c154a7e2b786a0a53b1bd42d547b390361eca94dc67b0ef94a662ad8fdaa52f01ec264529581c2112a949c07509914a4606d8448a51f002c0f9528d9482128c51a528b90161eaa944c14909913f8e3418fe2a50f0f1c3c752858c5a18fc13452838cc64a06379875ea4ff083401880410252439293ec22907ce) (ReplayFast.packedGroup 6 0x11928bbc92f089e14848bb88b0a44f17643708645257a22f414b88b5244e09a2a0ec2b10cba1a82a0dcf2f04aa3702965c6bd259550661b08b06a82f27f44278595049e1a1aa0ad2f5023e04e417c54138a6e44f2a08c6790546197434e82690b960744a05540f8c3a424aa06c6f90e0a2c0aa05c64d0dca1652a04c501280f501c47e84eb09da118c1fb802aa80f11841fa84e8a1030fc427c9081232d50160ee81cea80716244c690a290d70b0c43554018c8a17644fe884f0b261004342410b87ea0fdc47e802b021605da9fed3fd0db213a29ffc2f5250a099c0b284eea7fb13b427486c308c20bdc0ee88fca1fb42e487b90fca7f717649fcd25711794fde37086e517e54fd632d88670d7a4022993c74b264d4af63358645117a176495e53f38cb6198c51f53f18e1a1dda9f7c64d06a61b9c15e90bd230a4f5644f861d27a94fb6119865d0c814fae85c909124454fa6280834ca7cf1ba42ec93dea29f0fc427c914ea7cb1d9480986270d7a1dda446c7650c5a22329f1c6510dd217649ef92c3244946168c29092944710f451153e18a522f1a968c2bd06a24b425edc5d917b54f7e18e86ff0e45124609b849080c718040314ffb8e8e3fea8ccc64723314f6632393d8906f04c441b42f182860bc2833c62920cd4ac609792b09067149c41951d98e8e4762480c64912014ba638292e88b7b0f142de47b98a5e1ee2349c1270d25438628d90e0a03701f480d53db857e4f6a97ec66b25f94ede1e993b6a76b04bc9da53b387ba4eca892c04922494d5e0979356a66f080c99b42ad8cba0ab2955c2092555075610681d48d77142435d53dd8a3a488a8eec52923b9441e37d9106a78b04fc9e253bd84464ef293cc3e524f149b6111926ca6d705249b5536384424d8a9b6c13926d94e0e10e9382a67b15d49b35249840649222c9c6450b25499e314933c8b6f0f6c2db488f8ce2223a923c3d724cd02d605d80b49817087c92349698a62302a441c70111051e5e3808796800b00fc00243d587aa25a294dc7132535469637a91a4871b0f5c1c641238c56048a7f7c0391fdd4ba61b192e9210d4f6e116836306713fee2c08ffb218146668cc92fca75b0b1c9d653d9a30a4bf29ebc2a3242541c63869070a7ab40cc19c487586d621d29e8d3d10ca62f5a9e8c64f27a22f3a9e9c805067d4f4637887610c922f4a9e7c76117a5497e308861724bd4f3636584eea237089488d53cb8cfa17129e4c21f03c94f1e1f28699044e183a2dec12b070a11c41cc85bd09594f16244811ca7870f8c26351f983ca47e40f341d78386075a9e0c6ed0b490a2611f828901354efe06a9144a77b16840f453bb81d204c408253b9826e1e3a9dbc1370e3e12c29dac2dd0211112e1df844aa76700ec06d8081003a0e729d8c14901be3f9a9d7c711093940ee06d80ac813f089c81d409d813e027432053ad858a00aa9d5c02903cd4ea606a8442a24b04ec8925121857e0c548908338a74f055c0a990a290f71254388887b09254e962c585890daa1b24249929387ae0eda600d2931722149c60052938a5a148c5cd429380f24a4a145c2930c6e0a2a9d1d0130dd61bcc55253a191721dba80bc4ed09de116c2a147b98f72405a9cfc2c3203d1ee63dc88b920794e762c5858707394e6e0689144a733116c29c84e8a21f0aa48874fcb8c8e4ae27dfce271f9610647df5273824a49ca9cbc48d02394e56872883b095d4e4e0658d0aa72316445db5275820249d29c7c033079243929c6c3d901014e2e396873301e94e263408440a70f0b74193538581aa02da932c3e1073509c61f3926484cf099c31782708f6704643d983aca4cb05249ad4837895a499441b53838b7607fa179c1e505e607a29c0c14b0e6a0f9c263537f870e0f541cd537d87be130a9bdc67f22124c2c1465379845202029bbc36d0a854dd606880b6a6e717dc32c869ca6e30f641da536f8f7a06c29b6c0f102394dae1f1857509914a1e0229286a623031498853698026006404042ef8022005c04042e785de0b9c36d4d1994ba3462988c12f0422094c16d832525621fcc0039310a55b4ab4084536787c627029b2c38907394d8e17381e885e3043c17482f10db5025609692688127024c04a8640a6c312149ae527787c249da983c217260d4d7e03d811e8f2300bc3c842b38cba0aca9aec13f24654d6e01a80d70101111e9ad844709f62f029adc4f9088d0a0e821850684ef09dc1418640a6b3036c04a80aca6af03a416e8106a6ab01d403e8442a6a701ec03e85bb0c194d4609f848502391e363c687f9064507de3e681f6a69f01ec03f839d004e043a9a6c0e919f304c40828cf909554d2e07c9084a06b01e481a53498406070c0ec518187aa460281dc0e120754d1e1f28444a68b00cc1e590e4a68711c46625341812e428a99ec63b26794cfe9358d071a820b7c64a533d84de496c136533b991a04c467953398cc64c96360900897b717545ed4d8385b604bc0834d67909e211a6b2c589264a1764562c5cf17c92b0e2c3858915832b0456285d51585247e6b28d670792360a107c20f123e344a99bc2df24914cd609a812d193d419e31d85890b1a419c0ff5333807200d41375331a1ca1c7c3fb8326a65f030c996c087014d496e2c3858d24b52b4e06680bf18f92b365698acca6270b7c54f526ba4d6)) (q (ReplayFast.packedGroup 6 0x55864e28a3aaabf1b84a0b555d8dfe13fc821888d29b21d9480985090c5a198c36186f321b2403c459822d107e28fcaacca3b27ce27d2855c6732a6642acaac88b4a15754cc29290aaaab7498414782ff0c324132aacc6b529c5555e08b8bfea8c306ec86a86cf087a10fc1149460aaab25a45c255538dc2193c2ca55518a52477426d554f8656288aaa6c3172a35552e3319214a97309a447194b8aa9308cc134488d89fe2232aa3c19310bd5516251855caa87147486c4d6b874a35aaaa0d1031172200c424844f0a421dc4a9fc61b09bd54f62168b84aa771bfc36f9512aa73143c89d49c5886a4ad2482c031120a165c2df89c4a00b146480255378a3210c42ae55358cb61b3aa99c6730a4a1dc2a98c6730a561dc2a89c2bf06c6497c85c9513230954be037810d1d2922462998363057e1bfc28092e70aee546c0a6849f062e1c944498891201a3fb4a07552d84660a3aa95c62d0c6a1a72a8bc7172a2d54a603b80750665549e0dd837c84c706ec1bf425d84ba098c320540fa81e0d02a91c2332892197433c90d50d9e09a44f69522aa3b5474391552583760e0aa91c223144554861c1827906f9547e079942c8b8b19d42e2551d8b96288c35154898cf250723f3c363057e224c448900d1fda1f9c1a0948921b1546e1548382a66722f445a884f0cd64fe43438317052e0e0a085c62d0c7e4ccc31a829f250a27b40ee810aaa3307bca8bc67d0b854bc611b92f0aa2b04e408e5231863a48c28c2d25f2309544e44f861d2066421a972c67d25c9544633a87170bd21702a87c2bf068152be28194aea9fb10b42105317803253f226ec2bf0e920544a2684dd262d543607d8120a4a3494419c54d38ce625a4a7188b4a5830d548e49251a1ee1d7230cc67529a5184e92886130c324b043ab550b8a0654263318764a90f1b0c31684eea7ff521c9ff53d98cd64f62a22c67b0e265112a0bc5d9282d541e3f182e0aa0b0ecc2e455038a060d3287fc67f21fd54063238756a9ff0f7422454fd80ce043aa7dc15b0a7941b6112906ca9f3476426c54f789961262a7ac29f29c953ce28193e4a98b08cca6254d5a9aa22f2807c363057e13a42778509029a403c3b654f18a065362a77c65b242a0ac41bf837b028e0ccc156c221211a0ab2599c42d166546261f6868523121082a76c6790d9e53ae145821d22b1534e32c94d2a9d30f9422154e78cd64662a72c23325914c5e98b8340a9c71d2c116943b87da50ea807d00f06813326311861f1992221a928c7451112222c45888a524a151361b082bf02a25132a70c6f921ad537e2c486051b451f4e3e988ac9b3b074c9128d9d05c953761b292d0a1ab0aa486a42d185a21652a6dc5cb0d9d536632d8764a9af40cc42c54d59162403496854d38bd21a72a68c2a90515533e33082fea99b18dc13654cb8a1213c2928d2510ead532633985310ed1531e32e826ca98b0a7c1369261242130962ec8c24a987043417a54c18c8a2172a5fc17702fa02440ae54bda4c205caa5dc6c10b0e3fbc17b4c2f974210b461754b985fe0a3aa5bd261051d50461199410a96b498413654b39f263e6c38f8f6ca5070f7434f4abb8a064a0a2d2c6f10b492a4655d842d152152c611690fca95f404c36186c502b6140c85b94ad8c7e13baa55c039006e0bf23b5c67307da1daa3bec7150ef952a64549110a94f07bc82c547b8e964034a3d50738a5e41caa52c66b0c8e4612960d2c1113d42ae85590baa9435284a51c5310a522e4aa50cc150a4e2e8aa4fce0d031e3be29f6c67927d952761ef84caa9370f6c24a5499892e125422e83b690ab1d3c33f8854a92f14e4837547ba8f62222a4ac2c306dd3bf67088e9f030e3bf2a49c3dd07410dbe1b7914ca92319ec2e0520f8cc64ce4907548f87be0e82a46c2970d15522e01d80390b5552260cb830ea90f099c0b882f4a90b050c087548382b6520611e91dea42f160490b547f8c721b6aa3ed3ad0db551ee31086b706714876385921ca8f3172c1ca902285e70e541794a5f94be173453154778e1e1702a3ac6c50d9a1cf2a39c3ed10b951c6025804d0b9150d63349434a8df194c1f88410a8db056c43543138cd2175437d85b285830c3c18982c10086436c0fa546b8c361042a34c033005a104aa33c5d50df61c8aa2bc58128ad40de0138029206d51961fb83f5275a00ac0ee82f6a8c71604338885ca8c341b4489545f88b61b6aa2ec66d28b1516e37e8722a8b310b4342485790ae1a1226ec7ff09ba187c44554578e0e222aa2ac5cb0b7d08d61628234a8a719ec38985c2a8a308ac42e544f81e6043aa26c74b108a212c44591030c420d02a02c3df073520ce1d48833111d08d611a9404a89705441f98ac6a83f507c0ae5449807200d4133544782ba03cc0be544583de170a932d1a524ca16faa21c02702b9510693a815ca87f099c0b282f4a87b0364056543b8cae2172a1cc16505da099aa1bcdfb1d0a068478850a58cda4292a1ac5d50d0d090e11e84c48483090412190b6a867213c34452c58c8a4b12a18c3df07393bd638785c29d2b05f406c89129c17382c77a81871d2950be37685eb230e4dfc2d4542d828a043a1d9c04d076600aaa15c07f098d45fe263805122fd50a62e68c46a84f45141455425827e0472a11c5d5186d0e461c88464a843008c05b541f8046) (q (ReplayFast.packedGroup 6 0x191c45e88b10f0a4ae42d293d9037627d451b879d029a0cdc0bc92e7014628d4513852b107a28ec37a8363117a22d44278827103e19ac37f83ed0c2610b47fd85cb0842103c51e83a3072a460c81186cb0c5a403a41ec6df29ce22f445a87eb8cd650023ceca3709e60d8c45e88b1201a22cc89388b5109e209c33586ff057e1d2c1a086210c46222c226940114761bd430985cb0baa28f43ce83a326fe408c31684e90a1253f4513479da7964b940f790b11469184e342842d144d13f61fd8363022a22f445a884f0cd62f2c27e8a430c262a9c5c28649085a4ad4342945517c1184e2808363117a22c480688b3107e449c45a88270cd60fec37f82bf063a1b8c9f39467061e0c343928be117d207bc3308613029a4b9c5de8b85085a0fb4295902e8c270d8c15f834104560a7c33e879c89fb0fec5e5850103760d8c08a88bd116a19ac3a5822d241e22140a6817901462e14325884f103e50ec21683ed0b061a14208840f0bc213f41cc880d10990bce2168685081e172c17945b3a442137a269c65328e5116618b83290656547208ac3fb06c61bfc38c82bf08b204545f791c509a5045622c81150c260fec1b186ff057e16cc3f3c6df09a7194c26945b38cb2290c41e82b1116a18644348be90cde1f9ca6d85b28fcf0ac40f7867904661e76a5a828e8c2711641b182bf045a20f490f88b088b304541fd845917ae2f4ca9d85a506a628e454e82b129c911661fd86ff0e32184c5f78bc7238a54ec2d2850106a628fc55184590b7e078c8d292651166172c1f0919307ea20fc39184ef062e0a7ca1f461383761bfc32c86130f3a1b7c3f388b3107e1fac1588383062e3fc23f5c7e71166449c0dd83630dfe0afc51b88912a3648ac51a479d87f6290c3f582b10dc65394553461383760fec12285a5134226745e5850128c2546a08ac3fb06c61bfc15f879d022a184c5eb93d10dbe134a309c3fb06c61bfc15f81bb0c2520f629490d88c2720f4370864f09a64ccc5f744d389f24814888861309a6227c7f69033281d4cce52182b10cba0e0c5c283172a6622cc41f8ff1a9b61c8a41ecbe1216a2df23f3c1bb2a9a1f9a08ac3fb0f3a0d8c37f9333022a2f5c5e98a39107a22d44fe9410907b424c3398b7a88b30d8c8498673170104560dd86e106c61bfc15f87eb27de04545e38a3f1546140422c88b3224e0a7c085838320620c5c7f8830e8f9b0fac807445992d22e0208ac3630dfe06ec370857f057e1d2ca8d83170fce22cc893883f11160c3418791070e4a1c8c0958117022a0f4c2ef84ab107a20d43e68459001a07d23f3c3630dfe424c86c89690c3a14243f38725093e15dc2808b788fd706ec1fd83630dfe0afc5218bef17960ac444883832aaa2ef418b87eb11654cce1fd879d17c22f745e78a3b2a7606ec158835307062a7c19595228f3b16941fd8be10afe16941fd94d3170916961aa953a87f716941fd83630f3a22f445890b3244f0fc427a90f087f7410c1fd520f8dc20d8c45e88b1201a22d4335864b244d0fee1b1879d117a22cc41f86ff0c920fec0dd850520261d9436e86f30cc64ccc2ec9559239b535454f479da08616943ce850f21b22aee458900d216613d48e6479d8e9a0d8c3ce8abb059e20249f987650a0a2f4c51c82b10cf2435411994b9241d2aee55d850517a6557697d8a9c957753645518a4b8de6404a404c6e1057e0c740e992d106a2541c3ff479d979e551c5ee45a59576292caae955f22e613cc32f86f106c622f4458900d1166449c3f188b5109e207c33587550dfe0afc32484350d0a1a242e585a5204607441ca840b0826188c0628341210e094c99687990f3a1e94404835d063a1b8c171830f024a49a2aafc363086a4ad45e1555d957655743788761178d5576aae955f0dc22aec1b186ff057e2f1c9f98761242a1af454d831d2ac222cc893883f061a4f7c88381ef0b961d0c5e2556186c6424c3398b78aabf0914aae8abb178e196ca9a921525c22a6c0e983511e55557655d8bc29497557455d83630dfe557c8218a4aaabf1b8495e93fb17820a5c18b95249497303c28287652026198c3798a4b29aa2acaaaecabb17822f1caa3c50529b1546637193dea8a31ad426a91d18e9608b4325885c957753c489a85032aba0d8c15f95670cd622f41fd88b5116620bc55d814d28a218b4321866309de13b4ab0844d08b61424ab1955f0dfe47445db5451829a22f4459883f224e22d4413866b0a061bfc94094512aca3fcc18e93e716fa1424aa3830e95770d8c45e88b1201a22cc41f91270a061bfc15f8341045a55843318abb0ebe559435e86dd063a4f7c18685cb2a322f6aab3d4f1226a140caae87670dfe0afc3a58bd317ba15fc370851d21b222d44598827107e222c226956709d613bc31683eb25022e042a18aa30ce610ac210831d27be0e8c88385cb25ca2f92ab3d55d29e22f4c28e90d911624034459883f226a2f742818363057e05341a0822b045a4fcc51f829f250209a41368aa305fe498418e9059220e2f92a28c8bd116620fc37f92810ebe559436e831d27ce1c942518bb687f70d8c45e88b1201a22d4335874b179e4f441fd86e1244f505c9ed43fb917a22d44fe866b179e4f4451c857f256a164c33183fb28a2489a976c6e125d955964e28a9eaac708b49ed92e9220619ac45c954317a5) (ReplayFast.packedGroup 6 0xd0445a845509aa217433983ee88ab0c84116874b052615fc45a808d022a0fec1c58b98867710a434f429391620c8411690b3116a023408a800f07f61c643a5833b08ce145425188710a8e1d9c29d8b99071610ac6c68d7f07c60a4c221433b86420afc1b188b1201a08b4046811507f60cec4438bfe86770d8c190808d022a003c1fd86ff0676306427a90ab17490cee15f836311624034190822d0682023408a800f07f61d2c3fe833b07de195c45890b3116a209c339838b08560fb47fd86b5084244ec1d1951118390fbe04683fb022a0c8415f836311624034116888717310cee3fe822d116242cc45a85470e96110419d8b99175644ec335945086430c8408a83fb001e023455d8a52871310c4344433b871610ac6c240ef886a1924344408d801e550c190811507f60cec077808d0e9615fc45a811507f60e2c5c240ef864204541c4408d864204541fd833b011a11541548679116a0c8408a83fb0e962f8452180ef0bd22fa42c0866f28762e12077c11507f62f8432c83631162403419086ff07de1a7c279842901dd115600788b5109e04541fd92d317dd0d763358684811b172c458900d064204541fd86ff011a19e4154835d09e6290c11683ef86c62f841f784550cb2403c34f83f508af0f741cd435d811a0aa433c835c88ab2f841f786592506464a1aec00f0642172c1b1811507f60d74077c0ef1162403445a881f14860fbc32b92d887df2f84521865925a2408c37a8aa686bb10a4215869f0cb22e92077c3ed170902362e58321022a0fec19d80ef17de17542f1866b09e60afc1b188b1201a0d040a69087116620bc45a884f0642045400783fb0dfe10d4324868917c2290c5f4845529aa2a9c37a81df011a1b2c22d9183177a0e8c28a84a308e90236324866b109e207c1ae84ef0c5a02320efc74b089a1ad41ae885c81df0afc1b188b1201a0fec007811506420cec1a090870dfe1d2c07781df0bc619ac0a688b70f0e22d4427881f116610d4324868908aa104430f888b07de1c6c22d88310ab9115604383fd84a61f621f7c8b70f0e22cc45a888b10ba1c6c1f594cb0ab9077e1fd811517dd03be15f8363116240341a0814d07f6003c37f88b3224e077c45b8787116a0c8408a874b01de0ff433585e10bc61ad4226884f103e133421a86490d1251a442e83eb07de13c4284855f0aba032425184a9239d0ff635a8a6517560e2e339943a867708b45214321822a0fec19086e117c20c84371811507f60cea1aec6230f990c8608a800f07f60d8c15f832106ba0e2c459954287170a7c119866104da0c7437f9127107e0c349ef926103de4164147867917de17545f4435d801e550c190831d022a003c1fd83630dfe0afc4599127107e0c349ef872503de172c2518be1220e2ef4a8b8be8864304541fd8321067753d45534321801e0c84aa18115001e0fec1b188b513fa271414f823317de197433c826903a2448caa94321822a0fec5f042f388564bba11cc7fd21b108c62a08faa83eb146451441158dbe003c1b186ff0ca613ec28e9204801f0fec1b18115117a22c43c2800f03ea3f2c5eb41f5801e0fec5eb81f5001e169451c41f587f6003c5eb8363022a1b7c45e800f03ea20f4a7384f30c8e22d4427866b046205345e0897f12fa2a745e7866105e618dc31f823884630d8c08a82bf117a003c41e86471162403445a884f0cd60d041158a9d05e62f3a0fac2bf0dfe0d8c3f3400f801e05440078363022a22f4458900d216622d4427866b07f60afc1a0822b0c2e188c1c583fd03ea1aac37086e309be14945d282f31a2d07d61fe838b057e0d8c08a88bd116240341a0822d045e08c431086170676003c37f88b3224e077c41f83fb0e96222c22b8455089e0c8418e93df28ce0c3c18687250bc6178409581f5095620ac3e74321917a22d44fe835d100e36943c083210066172c48243fd857e0d8c00786ff0fcd0e2e15f8363022a003c37f87e707150c8645e88b3107e22d4427866b0dfe1a1439093f9079e0c84255438b857e0d8c45e88b1201a0d04116838987f6290a0efc04300820c52046c68528f2103a007c1bb06c6045445e88b10f0a13f436f864729ce4ae42798613001e077c0a6817902ee028c05586df06c64f6419b858f29ce13cc32388bd116a213c33586ff011a16fc8d29265021a172c00e838907163f9c342900f0bde0ff47fd8bc4811b1b7c1b193d9066e0534a7384f30c8e22f44588785257222d4427881f0cd61bfc3a58a9b11e223d49738a99011a2a3a0efc363117a22c480688b5109e209c40f866b057e0d04115862303be0bce2df92cf2591077e330866b053e09a41368a8f03be07840518531085a0bcc34284210d7a167c2ea83a323062a82007c4fd0dbe04541b194e709e606ec45e88b50cd6003c0a681790146500436f836327b20cdc0a694e709e6191c45e88b5109e207c33586ff0e962f0c4c2898125ce2edc5be808d8a56134c21683ed0b06161434288e9081e17840468399101e053c3bf400f8c2613f436f811506c6539c2798647117a22c43c292b90b4a22dc3db900d1166449c45a884f0cd61bfc15f874b06821884118822f1116500422681bb0dfe2a7c5e189851302042c81884e9176e14242298451022e2df4007830f035242943ef831f017e0a62309c4fd0dbe04541b194e709e6))))) (q (q (q (ReplayFast.packedGroup 6 0x173c22c8beb07aa11645e685cb0d9e11644d285cb0dde1af432e862d0cea51c43a1850120622e7ca9286a30436553a1eac459179a02c492b845917b244b444f90330dea1af433a85cb0b820f543a192b50dde4b0c5df849b09463edc2c88f371fde4b8e32e92fea58719d42e583b125861974522948325c62c1a961c69b25861a72971d1c9169d4b0e0708442a4af11643798bf69737146c5cd4b318a32145459847978b9e1e5a8b7c5cf22dd116622c92c308b21424058853115da003c92b8b2ea15342a45a152c98bb25162961c5290a622de2925c5290a5e2eca90cc25b018a09628efc20d2815438e0078af6a1b750048bb4b9f837619d415a952f144645fc2be481386e21a8a3f5c5010f73056ca5691de8d7f04cc0d890e30645116636e92b501621be45cf87b908b2003c3268365240a1db445a80b1256a1fac58044598f7202c435f800f08b2204c05890a9801e2bea409c1bb05ce28223dcc0b1173e4ad48e588130f722d22409c64d29c219ac2ec88b5116227f442787850b261a1420091968f73472c35f8b4308b21ee450a4459a3961afc4098b432396204c4a0893f01622e7c95a864d0df21b7486d90a90ce6532445a88b3282e20fc5a482a908b2549286dd1cb165d42a695a864d0dba4fac56f481381622e7c95a86f906aa204c85e4b9fa3961bcc5a686f301622c5e0078b048d7f472c35f49978df2538492592ec8d7f02c435f922311621e1400786f3225a2d3235fc0b10d7e22c43c2912d0de62c12448d0db03f11afe05884518df21db4a64836515b902c697792b5259202c432686ef0dba22449f58b0286770d9435940b1a3964bbc22892b50c9a02c437786c10d7e2d2c1aa8a410cba0ac44cb88a713fa207c33c93ed04660fac942826d09f60744051940b067610424cbd2ef08a21b74889499389f6465a448d2c90a3a1146377928317ea1bbc2288891162e25a45cf4451816211443dcc1bb05cd114637792ef148211445e4899306aa1ee24c9c6ef259d1ee695a92ef0c9a13e436e875d113e40cc8544451a56a4bbc326857f0dde1ee44c98b83169608b49918531045d0b9e37a86ef0d861b0435f86bd0cba0ac4a24838305ce0ca41958451211a288c21e869d28e2182a448c6ef17aa4bbc95a88b10f0a42f48cb88910dde2f243dcc0b10dde26544cc92ef0d861b0435f86bd27d206ec5a5835514820ac496187b8932726644ca93e88d671dbc3b6861d0d650cee2e5833a912313e497747af8cba1eba3dcc65d133226543d7c2b11121114e382877088a3197484686a0866f039c09287ae845f1d1c33983ed10ba200445a92190671077e28081bb0af102c697192c90dde2fb45e4866b266602c4a0686ef16964ad43798bf3132a266484988b10f0a465c279834c81634ccc96486ef17da19ac95a86f317e619349718bc9132e264c3a3857f0dba2c0ca0694e725fa4f6415f84f3116a22cc1aa888b104e213c8938a4103be08bc19b84fb17aa06ec0858b83206214c42168bbb0d0a045c3dc845308a2176c187813301614cce96486ef26470d94967506986ca41a2977c6ef0de62fca971d2c90dde1bcc5f990b517054b66335876ea59f472c5a550fd845a0d5487e48338e0e20ca964d2832591434629190d0a5931bbc5fa52c3aa4a0b9c84652b58dea4ad43778bdea5831c14a8952b58dea2bf437a928317c6003c8e58b44a5071af47cf46958d2a190292bc6c50d86056c85b863f09e148be33b8774a45719fc3bb4813913e3fb41b2876c8df71bec32385d522c10c4e323831310261d5a912c36506ce2b9a910c6f924ae5382562cbdd158a2fb25edcbdb2645487e335852f0e061da2907c3d90771473e388873ca34b0ac4a6351a389ea425c917876d10921ac4a9c51679142157a04ec09d2881452607c913d812e057289dc5312141448e20c8eaea1b33be40c090b1a4c23832855c3e526f1429671781871d6d41662818764a05f1c0c86b50238df21da2807c3e522b53fc624f85608da3080c3684fcb823e046c38880fc9b4b1bac3af434f85960d3a6d0d1d706ae074c6c6d50711493616a3586849ad72124a544727889e147c85d46c7a8161b1c8cb446b88d61c9a68bc0e70f2130761f8885c9833161ca6f4bab8dae52ea55dc7032a612a863289224947b07249b14a298dc2459a4e2c29f2a9126163248435103e213c4c282530d1526161f884f508210a4e2e78293220d2606328922503a63682482c12d0f2123c62e78c38909b44e429a884c91230e0c35083292a9d213633b8f9f06da0aa436790d50e2653ac1f293a881630fb4216866d0846108405880b31ad520f61f184428ef71de43bd86bd0c4e4022418c71329210ab615882ac8ffb50ac19947e786a229b23efc5352271161603e85848f9f19dca0e47cd843e0e0a3cec50522e51e061b083408eff19b45d8471b8cbe522a34fc539227918860c58eb48c3f19549604613831e38922f7c079234516ce28d90d28b4b10d47e8458580ea11122c1c66d08621a1229dc6690d0913f611693d289bb0db443344d5872a172c8a444d386c2137222ac2130fb10fee2828a4a87df14dc97143218a0a1d92149d2c32aa508e65e084a31765045680690b30b65023632e867925fd003e1fd800f022a023411c874b057e22cc149857f0dfe1b8444583210ca20d8c458900d045a) (ReplayFast.packedGroup 6 0x2afc4d88331056e553a4d8c6c90daa1624024804d13b212644b790ef13612afe52d86310c52550c350843f0c761b044f683312a9d296eaa6835f0b0e403c61595430b9618ec314832d06e20da498a8abf16ce09a4a6b8a5aaa9b18c431d85890b1a08a40ff828d201e2c6c2c38c2b2a86172c18b86d70c521b04196829f157e40248008a5b05761ba46198d311301403eaa187350b12163411481ff0c6218ec2c386290d820cc4807837106e627b41479009261e03541f2806322b5403e2c4858d045207fc318863b0b0e0a34aa682a9201d553e8048062aa9b550c19693150e6a18ec36b85870c521b049878377201240041348d5d2a93537c68a55438b12161c302822928e618a486a54d79542535c968554187ce54eaa9fc22928e554ee11392c2a95b161c2c694aca9bf34c4a6f8ada9a6334c41ab8355151954c631886290d41354662c8d51080635521cfc5870b160e7aa97ccab18da061c66554e58b0e54bc5ba94df29c954be2c38ec906ae227c684903303a64b445b546af87e61abaa91c6c90d821ceaa8ec6990705447e2c3858d0072087c88f81e6877316242c584870771347e68285911a3d544e32984fb0eb554462708540aa0f0d5c64154fd9d924ae451254f797d6173c5fa54eba74e42da676cced19c150a6a148c3ca9cf537c53694e586a23422a6fcc3d03a629b2a60c5870b125302a6dc2bd25a208b40c1833ea9a70b7495854cb8dae1b0417c54c780620834685539d8b1a162c9ce54c19592173456854579ada358c2018c5ca72b35546ab87450a8e15f467484f3019604d43ae9395114a11a4a2b42e1857a0d4c17054bb8c521b040b7875ea973345469f825118c9508e2c3858900f201dc3044c3b8b1230ea9cec8fd1d79297e2c3858914bd31161ef939c987730ec2ec85cd188930ee2c38589284630eaa5ac6831a7d52b610f81e6a957074c533507f857a1ba411681d3115a41fc17054a984da524695f80a92145522e2e78c18a90316242c386050d921b041c1947f8e760f9c861534181f24d02a3ec509210151e61f18448a8e70f94961546b8c5e18dc34e494b816252ac4a5546197e22fd42ec8be28ef314dc3bc511d87c64472a2fcf131fa2154c7ef545b9e263f642ad8fd0a8b319842f593c0a8ab15642ab8fcca8a3144426d54418e1a1dd27ffc44f1ffd50ee32986df0baa4bcc8884fcf8c02180c0404fc39f9e38ac20c8fc2a857389420f8fbc8df71b7c37d54179fa63f1c20c8e2ea8231c44265540f80ce01ac26550238ce6408aa00c06700d6131a9f9c67b0e2651c29f7c9cb1e2d4f7e2f89476893b0124026849ca3c303c48f0538d809a4e329ebc11b29ed421e21584fb1fa13fee458900d11661f8c45a87d513fa194411682bd06a21ba40e98aa1210e0964170921905ca165c1e6821321f5195e337822d0cae3fea8f2c663046e47943af53d589f24442213c3f3084d470e1b091c2a1e70fcc39390f3084d4f4e290844f2a8204541a088b10c3a1dc29e5c3d7077144661b69118a6f30af43739250a6c71c0c2978770a6671ab485c45b58e0e16d21fbc0b10ea218e41fb947ca6471d44a3f84f0a5ff0d449d152ef8e021dc2964c1171d31228e32a90fc8d5f149c26d46158afe5302209c6b50d521abc35b88a2881b104c30a840ca58716242c3860aa4bb02ac133495392a64b0c356925ca587424c3538952a56b0d549ed525f86c64bf292bc64721714906356833e8c4b15fc32783ed0c4944061199100a337088c0f3461b9d32061c70644d9a19a3fb426d84d90c361ac43b8516f9fda433422785212a7e24ba2dac6710b6921d633b8874a20319fc8805031812200aa7fbd19b09b536163a8945e9713497c8c293d52171224e0588039006e0bea43cccc317111fae285851317311bce7048e91030e3bca368c0430da11bbe5978727167d1ae60a8920d0d72136226fc447232d1166227815109bd0f568858b3e81634a0c05842e78dfa0ea4338916e8217056c92040b1821611643798bf701621b7436186ef07aa224c3c291111fee13e45e681bb0fd60b9c5a786f586aa29121eac10b0dde11641ea80b10dba2c1c37f8723062e0aa4a9246ef88b22f64377842b170d1bbe95a86dd08b21bcc5fb8bd92226229c40f84fb0c9a1bbc8158b868ddf4ad422c86f317ee0f5436e8bd92226229c4fe80b12aa636143778f570146074412a90308ddf11645ec80b107aa4ad436e84590de62fdc88988a713fa554c08586f50dde21e49e382b1148a09547cd4879a56a11643798bf707aa1b7488988a713fa02c4aa9810b014607447c8825510f229126c2c0a301620f5495a86dd08b21bcc5fb8bd92226229c4fe955303a20a5c92b410ba56a11643798bf70c9a0f5405886dd17e2042c5ec911309f610d445389fd103e213caa9868b1b0a074414b80a324af0944818c2671489042e95a84590de62fdc32680b117e2042c2799197114e213c5c3866d2591042e22c86f317ee02c45f892b50c9a1d141ea857f0dba1b0c5c383ed0cda4b24440887f102a20fc3c28ff92aa644447fb824b03a213e45228bcd0376042c14f903127fe2efc18b945a9f6f0d545084b9f8cba4f5a3a1c16d05e90f5605892b50bb211645f88459256a495c1ea84f907e2465c44f90cd0e86149c26d814d02a252045a7474388b22e1a1ead2b50162)) (q (ReplayFast.packedGroup 6 0xbe492d490b84aa49220f9c207060e07ca449c0bd019231d22e8c5d10c521b3c86a821d28e5174636486c11b42174439c46098b9e17345f643b7921605fc0c08c6a83e30edc4ec835f0c7618a453381f1053e09a20f8c3b706be2764568860906c2299c546858715ae07c451281d3112624d256bc36116d52b461db835f0c761b5c8004ac9808e012c14a4a678c6218ec2c4904d24b60a324ecc3b706be07c4318863b0dae162436089d9051a413417b49d9876e0d7c0f8829f13b1298e343909d24ad27761858cb493b318c431d86d70d822eac17b94ad051924d66838d13060617446824609926a07c41db835f0d9218c431d86290d820a342e887390d3a27621dbc3b713ba299c36486c103e21ce439d83e7126e161c58f863b0dae18a42c4900907062cb40a4806314c61822031c6310c521a8406f806294cf27742c383b7163e07c4318863b0dae18a43609009165a276434e86a128e6298e111826905ee2844a838a7c93bb0edc49ac935126e07c436486d70b0e163436089dd0e721cec4eb82270c020ac415b808103ce051417b933f14f92776360862920122cb42c381f10dae16346ae89d905620ad450881e706ae0bdc53e49d98b122c942c38b1f29162caa4ebc6c90b0e1624360947f0e71243e2c4858d043207fa486ca6319cd242e656819318dd23c604387d8912707c436486290d82172c367873911e1193615f822d24a117462c4858d043a07fa1dbc9d71126353c52f81f11a8227641db85d1204a225a2e8c1f10ba235044ec890d112d174636b8d410b121b0417b82f9209a2b421dbc1f10dae1b044ee8cb7076e478417c43b7876e299c69785d1017e031463b926118b117460f88d41076e277465b8a671a5e084456d8587159219343728a8d0ba21f6ca5882988ba307c46a08a671a5e08448f08c97025e243c48585870fea1e942e8878f064e35641df87192586041c03d80e50235299e2c38ac903e20dd41549481201e2b5a2e8c90b159217443c749dd876e07c46a086d70b0e16242c686c100820c1c0948d1d03fe0a1c13c904d0402087463b8d2f05ee356405f890b159253042e89150876f07c46a089d90b12163418c83b71a3a07fc1438279209a01ec63b8d2f1a124cfc8b18cb70326334c7408c5904a202143ec43b783e2350416785870b1a0c1c65b83b7023601ec09c81e924d50ede16781f11a82161c2c4858d0b1603c4935931503d2356403f85af076e354a4ecc04900962772449c8930c6218ec314858914be299c933829f13b209a2533c6d7231e1f9e6988b750fce2b6a449c9d703e21b5c36082f714ce16342c386c103e21b5c17b8c2b03ce01ec03f919b295a30e42c486c103e21b5c17b904d05f2224c36486310daa18ec2c58897257e428c147809723c20edc61b8c3b02fe045c6208b5703761ce49eb4c3b996233142d78cb898731b040f886d705ee30aca568589209a0be444986310c7630e407990a3012e0a3a61cc1f10dae1b0417c91e118561bd40f885890d821b5c17b904d186e054431486c117ee44c45e64c2b83e218ec314829f185609b261bcccd19560c1c6684c2b8dae224c360949094cf162482686310c76161c2c68069008e079c14f828e94c74c3467149d78b12297c62381f10dae1b044eb8d4114ce298c17c8bab15a347844ee4a638b12298c2c38c370b1a07ac6418ad094cf1624318863b0c520a7c134826d13b34134a5b49d78b121b5c8c78b4713ae27640f8863b0c521b041aa835314c62b4414f94a894bf18a499249dd996e0c1c68e41f183e2368c52f81f10c5230ac4ee832d0d9e23c24eec6d70c760dc480082970d8218a480483170b0e496c4ee8c3b18722dbc56b829f06a641fc5334c3b8c5207c43674c2b94be1b04314900903e218c431d85870b1a1a744788c49065e0cb486f81e915ae2dbc13483531856342252fc6c10c5240246d086310c76161c2c68c3b065e0cb40f494c121be333c146826906be539452f4ccf8d8218a48048ccf053e34c46ae4c49999e312286fc6d7231d403e2e68d589883403c67748f19876161c2c48bed11e23102807cce30b5e33ea686cd0d1b4536862c4858d2615358e6b185911a1d343669585af1aed333e2c38589285130f66d18d690b22345255fcced19f5296e653932919bd26c69948cce83e307c4aa1832d262a161c2c489b122b64a5431d86290d8240241348a5b157e3572615cc3929562b5a55fc5872a91296e03988978c761b5ca7541f193624a54a1182291bee3f9caa1832d262a34342c3858922b6437c1f283bf14b61cd438c858d03fe0c5c31d86d70c521b041b883772002402444b81f11a0a347414f94de86132cb453e835315d507c6360862920121b5c31d90010b0e162402181f1163e2c945968a7d15d6191437282bd06a634246a98203272907c636086292012161c2c48abf186e30f456481f10c8e1b9c1844abf8d8218a48048abf0dd21b9456d4abf8c8a15f427986c10c52402455f81f106112afe2c48c4715a20aec6d0829f14c50c2602186c10c52402436b863b2002151c4ee83091ada35bc6778135272527762c38adb16ea0a7ca7343098dae18ec8008309053e34c2184c0431a9e0c249ca48978d8218a480485870b1231044ee8c39164e2b5c44b8c4916de1ba41a9864d1a3a354c0f893949363550c39a86290d82) (ReplayFast.packedGroup 6 0x146433992f8987715fc88b4c2d84a63c6a5dbc6470eb513f615e815109fa43c235cd0f10c461ae2590c151045a19541aa8511209249048a74b1d8336064c74349a59bfa065c6eb40139d7637d473f40118022412c4d24011934a2c74590867f00de004c0088073127e24640ae8361292e131c4b88bb70fbe25f2590cb1d127e2c844be806f00e6132c48c8361176e44344b84bb780de004c08d8919132a128c08b836d1d392c8648c806f0026504c08e8971022e1f7c9758976963b46c44d24b0b837605f2569c50520251f4e55083510fa52b4614f94488e371bc438d4abf8a0a54224eec365057a0d4c8c249bb8096011c31f8635052914be297853112b92436294853112bd1ece016803f264107560ea926326ad124634183d122a10156060938e8017224c1cf86d50dae161c2c686c100160154656816b02c2322c0818cb7103231ac05f8491196633146058caf20a22b42248c055018202fc65d8cc1196507de38f849080af003c53f405580160154449816b19fd0156005889303ee058402a8ce5017e49846374055912633a4646800b073e0e5436b85870b1a1b04605805519c20bf402b8c6e83ef002c44986d50dae040c40c89bb0daa1b5c08181f7001618e40b794bb09de1ecc0608abf0aea111c0c98cd88f671b5431c816f09de52ec40c85870b1a31a464087b3181631d45698575088d1ece40c816f190231dca5d86d70d82414458541f7801618e436a86d70b0e163436081f71816015448689dd02de52ec82884ef0f6631a46408c77161731c416f8a9b09f22a9a3d9c6d7001607dc02a890d13ba1b5431c816f09de1b042c6858718164144a5d839f01822afc66087b31b22327c6888d5715a316449894abf8326335a3d9c58d0016161c605839f0146312c5d58cc10f66323c995939119491ece1cf83950b0e1ecc6ba8d531a1e358c98947b381ce11c43d949dd912626ee1db8cca921b16342c38c0b073e0e5436088930dae05846468ce118de33a417e805785be030454f8cf119822afa02ac58d0016161c605889300aa015c36a86d71032040c0b0827f15a107de36a86c10016028c44986d70c5207dc6728cf3191a02fc06680e718de33c46978819189633bc081815508e205a43af87b283ef002c31c86d50dae05bc0b094bb09de040c40c81f7121a31fc23889ba921b119c06080bf1a6a34dc5d584711a6507de02c890d1376030405f8d35189607da4ddcc7518f23134569490d8daa002c05180590d920e8c24c81f7017e31a40738c7f019a1eca40cc0350b1a162c61647b380b2161c5db8cf9106e2ef45d984f50c9e1b843ab909f28dd07de69b8c931a72039c67c8bbd09ee2eca005c63b0c5231940628c53189e312c5d5800b1a6632cc69b847104da029451a400b98ca02ec449890d0016243c1bb8cad18de338c185827f19d5002e4868c650176224c005827b06ee31ba005c90d189e33046298c4b1756224c02a805900ae0e7c4dd837719e6338c6208cef070a11c41d687b31032002c0fb49bb921a224c1bb8cac921b313c6608c5318962eac63280bb112602e436485890d821cf4487890d161626ec65e8cc5196a30ec4ee4b0b8d921b0439e8c5b19cd26ee48786c919821b0439e8c4b175626ec98c85870b122c745908b0b1a3e2b2a62dc58919e633ec62089dd8e3e2c824ddc935121e1b2466086c10e7a312c5d5858926322c845858d2308e211b44dd8c78921b243c48689dd198e0c1c69549dd921e0dd44ee4c4b8d921b546258498989f313c6324c5398ca031c6c3933d18a5315631886291f9e1a72629c89319fd313e0638d86989b2eac625c3d7263526ee02380370d921b542b6816d08864e741f18d4e9127030c05e8c871b1e312c4498c4d277e345a449c0c3190e224c6c78cc118c602f4625827b18aa34bc62e85af1376011c9a08c4e93770e7c2c38589007226ec2c88c52989f030c6438c4f190e030c44980bd189609fc0c18c5a990f02f49308c869a3f0e7c1ca8d630b5e347a697c5890b164a4a660c3e519810eae1c283aa912734bc930889298fb31f40c38cbaa01f0f0c8724e81878e43926cbc1090f464dba6b4c5870b1a3274605820e9a9f126429e4d45853e49626a1cda11a0d350607487909a63161c2c485d90baa26f2697c0c90186315a690c135024e32f268bc17f189d341e02280431a4132e665c8d70959b04cc6a24acb9b224d0c6ba49dd9a3627746a1408f811e025c0bd4ac38b122b0c56686090bb22b2a568cceb19c209ec67181c301ca3234656830b254a33a43d08ad0959b16245668ac2966b18c42c386290b121814a9d86a0945b2e945168355166933463cd80a6999f049468b4cc18b0e16246604ccd878a4ee2660c69921850e7e1cf8d689973362c2388cbe9957368ca5a8d8692370c1c48d4bf99b2e35c42398cbe87770eec5fc446d998232ac236846f197132ae6b784731979320e09d92329893012407c8b7487b3478424c43b987b20ee2623c6c90daa30e6024804d093130de31486c10ebd1f2e3e58bd4985b011c8fa4c2b968e2d4c1d48b388f97161c2c48c2c83e704a418381f3064a1f2c3fb4bab8b12162c9e54b758b1a162c01a90309657021c06280a6964b084c9434ad7810a029a568c2df020d003695585af001a0eb2533c2290e6a51ca4ecc04304121e2a49ac6d70d82))) (q (q (ReplayFast.packedGroup 6 0x256c28c867300de1d1c026804b003a011c035842b07da0e7416687b910be388c70d8e0318f6385c41188270a86101c1c283c11ff222d423381c512d2439c1d692a703f51ee621580491d5e10ac16684fb0a3219cc0c3819f214222d445b88270f0e0bcc2b0849f08e226843dc8dc708123ed23dcc065002e02b40268049234225cc32fc6bd0d861262166c0470f7101be4bf82cd00de197c47786e722da1474911891691f70d4c801465f92fe0b3402384fb11f501be166865312fe13ec32f804700de23ee21587b98f723882037c93b11f623241aa806f0eb523ee00e92648f7301347e884191f89197e161897f059a161c4af804909f6194c32f851d0f72150c4ae8eb3022e245a3dcc0b11b0a245c37b871106ce481436f896a8cbf0b344bf84fb12be14644be854308b61ee2166c95f059a520c166865f12da19cc026801d12aa24cc007896913ca22d48c389d50b024994a7188e08e4b0134024898a859b1c948b989e50dda25fc4c7858712be006c03482cd13b617dc47d86a305620792166c5190ea2006400d8047009210c47e98eaf1c4a150c0cf845b0e223e9c36d83690599262e22d898a8e4b1c944c7d17312d91c964bf8c4f116620fc89385190df21c644af8067009a0124034898f12121b8c4ca845b133a126438b8933066627541b3831d2a320aec392830d0b5e3dc42aa8f72933b1b8c24f8725063a24ca4cac71900ce0134023806b0a8626bc26484a31f7d263e89a895e8cbf197c940498b8e2212624c1c04d0092116c9d74981831a06246f1495f8a82257c4dc89b512de143427a897c92bf15040268047121a2604a0b8fdf09ea257a4c0c90d0a820134023941712c125f602680471f8525de0e181d485f702c417d4971890a46da4acc13d0236047c24780fc92a7094c595494d802240fa438c01121550e661c283c1073121861e48033019604cc3c547e1805a02ec3c1445d828a0f7c26584c30e5a4e2c178845d07351f5e03c80770c191f4e37e866d0752175431ec5b10c7a10823c9c6df17911c2636f86e715491706336884f104e10b48c44397907e449c37f831d2a320c342e59444867f0fb4336842085c310d4438850b219a2144aa24259853e48441459079211907c65f181d30dd219441678245134e0af4116835103e22a843e98d9d13022164430812f042240cc3eb833f243203a43c883bf072e0e8479392e11f1107c60f88be30ca209145fb8335134e53f41a8822d057a074c3748651114e229444f89fd0faa1f8c819900704b2486417082e5067e0f34108812f1a8107c62e5835117c6074c167824503e25184a7b865b0cea1a7415a81ed1e5507c63a685cb06a22f8c0e986510dd62c1c4a681f10e1e2fac2e6953517e107c615e874b0dd215fc0f887e10e6e1b6c22687930e121c2c5f58bbf0cfa11f42e0494d97c625345fa8b07283220224a6c35103a6194436682b90d8a1f84819941925a10bde05882f6928b02c416382fc927f10d459949398dd6172c2e687370e1e2d1a48cc0110102446c1138738922b0044070809f22361ce247dc6590bee4f02319c011009218ca479c1171d59239e3739500919b4b440e990330fc11c6e374920a8c9b3c746dc82551ead16ae37592288b4b13ec2d245a78df21c92237c67527bd0cee1aa895280e70aec61d40718cd60d9c8cc406f913e01b68198fed0a3a0cea01dc8b5109e0d7201cc66b0d0d00de32d8da4806b0d8c1aa864c802b01046674011806a00dc008806f00da00e401d807100e624644c1871b0b461bb4a17899d131e16a42d580150c8e19ac2e586270c5e1984466846f11e63b241ab86e7114e4f64427835f21e911be8108036806b11bc01a88e708de13cc8cb8505133911be00889190b4e246447388b1201a2b44008846f133a4ad4764893f239623ca237c01106ce00dc38c846f057e08b49ed92ff110e140c4bb446f806e00e449f846f06d243b22d3c70511f6169c3b448fb92fa14644ac48e7913e3fb400889190e0a239c1b3909291cf00442d3c67312b111be47989eb127d00de0088b0b132a1b7c56880371232003c49f91cb11e63b241ab81d3063a0aec6c64037930623ec473889f1fda229441f9127006e004458589950dbe00e401d89150b52169c35e86c30c4e196437c8919131623cc4c785c3063a0aeca7081ef0e4a1424188849f022211bc24b8970922b23ec47388a5107e26542e589192a3223ca47dc8e7114e213c5858ad10caa00444ca8039007602c48e58983253a16a432c85cb11f625343358685085a24e247dc00f1231239e5858ad10caa265436f90b906aa25145858ad11d9223ca01bcb0b15a2195400889950dbe1be401b803911ce22cc458883f0f0a3b2485c835511f631c4391831705ea23ca473cb0b15a2195400889950dbe430448a90b906aa239c4a2d1cb127d239e585801115a23b241b388e691f723ec8e58944922b265448a8c711305245600889950df2532448a4c71807200ec2e585d50b4e19644c74915914a20fc453886900222c2c4ca90c10dbe1be4391888306062452568cad111992c2e4ce8011132a2464007893f239623cc008800f127e1c6c4c18ad1119a463c9f186c50ec2263a01ac037006a2c2a635c29120d60a2a634c0412295318e8978c4e98bb35cc8034c5b8d62435a629c43525e5313e28c9022989b) (ReplayFast.packedGroup 6 0xa941be81b302de05b40b18cb303ab0eec4728f771e66398476c8dc51f1e09540ea48e58dd6404c1af837d02c60d2c28290090c4e4fc497b8e7b11ca0d845b3843516dd39ee1b38df186ca2b7a564c62f0c4e2b223a1c32d0e860df2661d30703da0a941464c5d8e0a0c3249cc49f13fa24e45504c15857a535c96885cb10021ffc39f89fd0fc60c5c62e40558792083409783270fee4e3c02a927f008a37725c8c51b0a2e2e42600c51d20e524364868c008777330c1dd4a2b8a1e1494515487982a23b0c73d81871be101ee03f807b09850eee1dd88791829400654182bb15c53f3e53f82bb15bd2bae57582bb15193dae0e181f2850b0a1447186409e4b0d7c1bf4f218dce0d4c9604e518a3a4b626a9cf251ed60b747284cd786ca400a0dfc2c503cd06f60df81bd19ae363425e85750d49335e0df81bd19ae363421e9302964f10fc21e894d0e7e1a641c049e9865a549a4efc53720dd22861088d0a87ef0fd41fb475b8abe22843ad49cd82c63bba4dad2db108d16c637e908f107e485c2d884690e410b0e161901f2486059c5254237a39608da49bc1e706521f323b1c3690a0a1d8a11bc237236a2aa2488c6e1102a20fc2ca872303a20c5c17b4237a08608da472cb27086a2c6a345cf8f1cc20b7c799464f8c9210d4345423791ca46d45e691b5046e2c1a2edcfcf06f508de15d864f046e1bac804862f0c86404c2d592f7059e46d45228bf10a0a2f6421a851106d242bc0f580a587e2074c37484f320021314165814d02c6136c1be8847108a0c5c19889fd103e1f8c08d90071542104417183cd0bb6029400a8e8a8c9f46d45f14237a36a2f8c11b91b517e908de4888663236a0c845ec8237160e2fc432786ff063a17649f389b5086a22640e8884f291a411a11bc23729b20ac48fb8169205124468da8be31222074c49b91b517ea0c7437f918f0d8a1d848314937a36a2c1a488d1b5148923968da8911059e056c6a98503202a44d4a7891e500d601a403388e50eb227344ef89e9126e183c19981d30bb20c747905063936a2fc2488d1b502b6354c92189109e5350cc45a4e5380fa46b229dc649086a14ea16bd18d06b90b564fc835515050b4e16a82d305ae394a16ace4305aa3ca282bd25517bd03de27780f7021d414607494d2a07f039c6c15031805a031487250258df2143c3b450218b020ea4480495f86a6257a807c503234124be1f8866b125e436c45a433d845a4744400833c9ff3161c37686da9feb08548ef4fc58cc24f02248c21309212bc60a2937c910f08f41b482908c23143c45b876d0a1e22dc308876e8bd71c3c2f586ed0e71184633987050a1e22dc96c88870c222bc2443c8b71152143c27b922c90c70f5c9d44611916e143c3b78611116e143c339886315e51846a6c82c98c223f1428788b725b216ac97b888705913f3e37590c50e76262c1be42c9a08628fc5a48bdd231e472c1b482c9154607ac0e986bb1e59221e7e2850f116e4b6430892f70b56200c51f822d110e0afc5804fc58a1e22dc91d90a117051846279850f116e22a47e290a10eda1dbc35386110eae2bca7e2c50f116e218a337c66f25dd024e04980ac983b1d2460e4fc3836e06cc6c64fbf8bee1a6a206c02d006610327c4cf3d1e6216bc78c4f738bee16fa7b8c0db08893c9e21f917c9e371c349174e9d8a0a00da74ac02d00660fb4324842d081d39fe44790a71fe938860dd92009c3703d4a164e178e6a0e0a701c32d2a49103621a840c9beb0da41a58259273647a262ad33705be1f143d381068023004462a4d9d802244726c8c011274d225e00888969b1f00449ce4d8d80223f3a1fbc01107ed35ce008938c8d4b004435247af80221eba6b1c0112a09090600882409aa70044a814d4f802250226a0c01128c90ece00883b29a73004474a4d338022501a691c0112805347e00893e8944700445114d1780224ff2688c0112249343e00893ac99d7004488d434d80220d3247ec01111f9027e008809e99af00449804ccf8022493a4a4c01112913336008913e92270044489491d80222472157c011055d1fee00887fa8fcb00443f248d58022235244dc011113532f600891149977004485148958022225265bc01120c532d6008905680570044015408180220202128cdbf04a23caa659c01107c6441264fd0c9033e0634744497d808a25f201ac6550069323e0228ccc83e7081c0f9494b8586252a646c51f21e5321e1a9937898ff1c0c9e946d180621b4243cc54710f10b9e37082e698f7143c8d1445d988a117219fc42d067d0b8627a82e080ab00fc02a48338ce220ca63bc52321b90c4e36f831298eb16aca7749958dc22652083c125020d31c60748d8287570f041d547798e2a1de2627c36d2201263e1b6898e987702c48d54b3381624d3a595c0b1257d0bf605882fc85f302c417c4b0b80823ada568c0b124d928a60588a2893d702c4a0a49b9816241421c5c747071526d637092c4933b1be49fc49958df24fea4c7c23321fd262e00883e7044e2352083c0e7020d25f6065900e834b25f47808f15034a37fa4bec97d1f5e0634717497d8322063c70a495f8f0a403415e92b90c2e0ce246bceb51c5a061c78947b9830237822c9c17f1d69101e0a8921b21e10b3638b947083f7538446b859280df01bc4d441c5831a067c741406f92fe)) (q (ReplayFast.packedGroup 6 0x125e0e782c920862d1216bc50f086a4b642ed893911690b2605280a125a2200411686eb2012190c82192f705922b4c1f88749179e2f4c335861485934b4488188b91006212415e850f2a724b648de8bdd0e221a2a0e7c0a5092e13442d592f707e21bac8048643202613cc50485050e0a0b2426b8a3f1472073c86b84350e2222d42ed884f093e0b5a164c849059228e2268c5ab208228aa24bc5ab20962912050c497014216ac4fa449781422a6c02a834b01424bdc551849701421bac5698a9c892f028453f83f10e9202840529043045a0b0c335850f153e4b6430a88b48587028482185ab20961ca202ac6eb15a60b0c0508a9d00aa053405286eb202613cc268850f0c22212481c40558586015424f80a1014a1bac80984f325ee2ac455a8435092e176c8258ab88bb740b496c44978586028455886eb2012189c28491410a3a2ae2161c6eb2026402431382c30bb614248a085052946125a394c23703a9176e2d582c30dd6404c28280a51472053427992f717820fc426d884b1092440c45b92d117a62bec5a190bf046d0b0e2ed80a10dd6410c80985ab02c6147416181ed065e1f32377c2bd0d170d4446642c385863e643759013058601540b39043291e16ac0b492f71e760b6416f8e4d1b56396c93e893f1cd50b0e2a382c30bb7151c268c05501421bac80486290c4e1d3411b84970e1a450493a853d02ba462c23d4497846e028482185ab03a90e3e8258a5485a708b4a8742c38ece150202ad04b00a907ce116834080ab41042a08054839f113c51a40558dd62b4c02a41c19b7a070412782551b6d07066168db280ab1bac809816325ee1bac22090090c4e450482180a10b56015419781ed06620294317862920261d347e581c1009a07cca5083bb1cc23c0438885db071e0dc40b48497129a4c2407186d9012e073c66741f3a0861bac0e0804d201218a43a6805506623f2c97b8441014216ac19781ed2026059c0a680a50c5e3c5423e81f30e22176c1c78497129a4c2436c8169039e252404b80e306e2395c7c28f2d1f4a0b7c54841f3a5ee1bac22090090c4e4504050901309e6410c161868b05a607cc21683ed184e2c546088c311806136c374844f23b1070637590090c521d3402a83311f96189c8a09043014216ac19781ed2026059c24a81c1077600bc0188e4283831bac80486290e9a01541988fcb092a4bdc2209043014216ac19781ed2026059c0a680a509e60eec78a81c1012e3fa41bf836908fa0b0c34582d30e8607cc2168a57184e0d4460a41c1892a0eec58592f7088202840e082c308fb4a647e942c388822a4453b88f3155507061dd92f70dd61104052901309e6410c2d587190d160b4c94c81c103e70eec5ce8b9317462bbc5c586e9089e53e20e0c4d1085a0da452b8c27162a2d8c6188ffb12d1015605086eb2086404c97b85ab0e321cec39f870d0e221c3c2e592e10a0a059c0b192df06fa0e0c13c827f21860f6c1f290110a7e0eec6e2805525322cda02acdfd1c763b9c7818ef10fa2030402a40a1865a1bac804862f0c5a189c821901325ee141459581c105ee4b2c17a82c523c645948628167021a05b40b884c30706548411390c323e2358c65a80d3014107061968b2b203a1bac8098505208616ac38c8fef163e0be40b3810d02da24dc0e082c3218a1cfc3868711278a130c7a4853f21963a1c77581f31de10b0e82185ab0dd6404c1968b1f05f205b449b80290706087c7f78b2b203a4024314862725ee1d34161872907ce119423e91f085870cb437590130b56410c58f82f902da0e0c2e5837d02ce40741618b2b0a0a02942798c0923d647bca8a827f166e0eec29f8b610dde2f1443c8b468ddf19bc45a88b1104e42cc3778b790c0e2eca377c8790ddd2d865e68879169d2cde5e88b7b176a20cc5e04b1f8d9a0b148cd90c4963728241b18a1496270d9c501493f84aa164451d4743927e2cdc5b142b99d963b6c3418ee4814b0d7c37590090c5e189c82190130b560294661832d06f60df410f816d03ce072417c41d5955229140f88b4e814b07541af86eb20261d0c804862727e2190c31792f70b562c6c5898b1f16c22d9c1b38df1141229cc21a918f057202925b3c23728322d3a5b0cb0106ce0d8411b8b6e963f1bac82190090c4e0d7c9f88b1f06ce2bf258fc23716d60d8458f4b138dd64024313835f27e24074589836715f12c4e11b8b1306c22d8258dc35f0dd6404c28290090c4e4fc4472823706ce2bea472ce7b16ce2c6a0eac1d506621bac804835f1592404c80e85050c4e4fc431786290e9a36747e58f3304f60dfc0db88e512992d9e1b08b669e9312e41dd45db8e22176a799c5091592189c9f8848b199a0eec38884b90e6e0f6c22f4e618aa615447e64d9d86620d7c9f8828d199a3f2c472c50907761c4425c85dba9361cda0eac6eb20120d7c564901d2026141431393f10bb61c441dd92f70dd6404c282900906be2b241bd82a5054e0df40d981d51b3a09ec80e862727e2176c388853f0c521d347e5871911ca37126cecd9d258e1cfa6e2cf491eee3ccc7b58eac83ab407437590090c4e0d7c9f890130a0a2b242ed87110a7e1c3c1bd82a5054e0df40d9808102de05b40b1862f052a07fc0e08dc50e7e0f940ea4dc5a03a1bac804862706be4fc480985051592176c388853f06f6) (q (ReplayFast.packedGroup 6 0x1ce275ccef31d120c1c7764de3a212378a6f6c6831f69379e092812f1d21377e24d8145285a130c05883e70e710ede1db952e9b3b049c0998e9098073ae474786831d5d272e3418fb08b270c2c1838f6e883b3a9474683031d210146340904b0992126c2a3856b0ac605dc0bc814526da498402884c718060f9c1ef89cb0026164c20e837104f200cc69d93ef0de636741048de6982b0feca848b9d021d164e2c98ddf030230526efcded02fe377a6f3c1331bcd3bae0b588029d37389476d81931d5d246606c89189d073b9c15c817f1612374c3418eb89b9f36e46e786831b8d351e74d8e4893973b9c7418d470d06272a75fc56b251113261f185691ca6132274dce6f0d06398a6f4c1811c29376e7e88f650d063f8220ec41d1bd206040bf8dda9d073b9c15c81811c49351e6a382b89bf336746fc8df3030e39f26fcc18102fe37923dcc0d312310e3e1c78f128b273a0c6fc81931d7d0e3e2c98ee0868f3a6c1c787b9068d3b9e82a8eee9dbf3b7c0bf8eb29bf73a140cf8dfa9dcb3bec74181951d7d1f4604880ac89cf363c27387d09da71384283446581ea0bac0f386db0052119217dd04d039a0bea0dfc2f9037e0bd265dc6d70daa32ea687cd0f05f13b0e035806709851f460ac84e50fa21b6a601c04118053aee03c8075098d3a6e1c78e789d03052c1994e7780fe4a5a0fac22703e90a86099907484df0a8410c42658c5218ec137425f84be09943204e758c5218ec1364e738c5a46fa738c627299939ae116932685df4da41774099816e008404c91da867b054419e4e61924210c448b4e5b94d20d4c51042ab85560de272bd5292289393610d81cc9c1f06240c38e0e980701146014e439c8639dc0c18e9a9c8706240bf8ed29c771a0421a8a909c67008ca214df183123aca6f7c07f066532ee0818cba9bd7162c81b4de99bd6061c73a41c59bbe071474d4de781960f446854ddd8066032c6ee4de38cfe45626eec3c91a15309e10682dd184d376616d8c268fc31f843cf80b494f316bc53c4219809608640404dd39ba63b2a6ebce071d96064c7474dd39dde05fc7474c9f993e385478081871d4911f6730847c9ba318bc11d823323f1371606380bb1c49328e0178ca296c308545b04b6f96de2f52479c021004a0572009c013193e23ca612c0cb18490bbe177815c95af371c56b8e24810b100c05380851c3107d602381f49b87100c7ad4dbd8f421e7c21680b49b6f36dc7ea83c71f7936de1e883c31f9136ce10f822505e936ae17780ac9b2f365c6fc400d878e00326cecec51bfe064c7444d97838a3bea6b1ce25030e3aba69ec047019e0202612c0bd1c492dbe2ea8c24966f4d2c0bb43b396de2cdc6e841b987ba0eca0dac1b503720202661c5591ebd298e32386df14c52dae7038eef030e3a3a1d9c0db16d50b1e16282c71a1e0ecc1c94c2d860e1e3260dc67d28e12c2676d8c1b1e1919961c18149161116662cc8664984f04bc9568326813708fc04d828e983705fc7574c15830e39da608c1cd209a0bf2607d15f02e52e2e0258b8a980700fc6ee4b9d803e02b25cdc0e702312e4e75c81871c612e2e687802b038e0bf25b7c187031a38ca5b5c2ef20752d9e0228e8096c704b46cb4b6187a64cc2224c68108912cde0c48dd290c31e8c4304b27891a048258fc13b163b2cac08d4109825e4abc0844b1588e226aa585c14926f92c260db808095df0c149884ad389ee2ba255cc51117352ac63a787510a7d2aae130943c94af3d041028f5294ab0b6c16f8f1e949b1904273809c94934a2c1cc4a358266531a515cd7307ce460a4d2c20d270d24e62b28e52926f143c903902491e739cc75d81871bd1004e0098199030606546eb4013802606040bf8dd887ff23341ff817f030a378a466c8cd07fe2692466cde71ce20684761489b825e1e4243cc16d2025200e40188791b9610046e14879880610147dc48039f6a371c2048fd08fa30e4c687441ba82e106c20b8e1c8c9b375420c8e5e84a319346da82508f9b0cb41be4743889e455c393472986aa08b432a933306711bbe385844f09f2134a203c51109ea0fc42034699964e10f421f889b129a0ad41c044d58c92213c40f840b09aa1a12345c14701be21c232bc2330b0e1984320433b845a0cea30ac22d06aa4ba2257c12b08e212ba308c02f1a7916ae2d093ab24ed0ed60689421076900363ca8817001913460708699268d097613e83e10b423fbc9b2825c892f052426143ff83022c720e6c1cd03fd0e3e088834702fe061c6f742d7857a0afc53e42c9909e4b4a161c7050e021c0c584425b8ab63b6a0fac0d3010107c67798f7b0ab63de20e7c5a125c102962e592d28143012c10e808080ab40740e7904300aa02848258c1a814307d405280a12086073c02a82c316b24b4488188b925ee305c8208e51181d01560fa81cf0142015405286eb2012190c82181f106962d020f8c1d306a208b496886ef10021c3438789fd0faa401c12d83ff03e2195c5e241f5839e1bac2d581f515a629220fac1f50b56410c51d92f7039e293c05286eb2012190c80984f3086a0e3c96c85db116a127c427835d0b96173439b870f149907d60e785ab0dd6402431385092282295482081f51491073e0e782c380aa0d2a0e7c2c3039e028405286eb202613cc97b82c9092e2d2416b85051685) (ReplayFast.packedGroup 6 0x17e62fd85f9010109de471869704ed0a76129829d12a52166638923d12a51cc627d89a08e570f8405046918e621cac36d454d9e2a153c78642d19d8a37fc0cc8f0084bf1a44823409381b2097c049426f9f5e062475b42398a9a2e8c137834b0a9a08e402a8bd504de08dc37c8747069a53648b9814d17822f4c5da93d1179e113ca70857f0dc237842ec916f11660d0c9108a2910b2222c1688a9c84df153455e8239847209bc1a683ba84df08e42a1826f1e220da47d591c71be113b615491e688c7384c75081871dfd09be11c834d088d08e62a68ba30a8609bc77b82391d9e118c0bb426f84de15348514463a6da05fc74b426f8a9a150c11c826f02ee111c9b68c9a84df05e40bb84ed09d6118c13790a51a8109be82e826e98030ac43b942399802150c2a68e2b0776111c7eb8239065a2cac60394be84732f545ec8bd704723ffc5da4e2b98020eec2a1854d088e427c7ca4c0781e644f47154c018a9a053460385430a9a3bec600832d02aa350468b4cd785521dca603cba317b22f5c5a19069147130062a6814d174630022fbc6590bee1b3a600cbd917ae335c5a14ba39802301c2968ba29dfb3f8c8004dfb86ca53526f0c6e10bb219aca709221116a0c5c42792cd06f12af602a8efa94b337846fd8efc94371b9c03849fb93f629641ab8a1a93f72af4542835513f5296652c835116c942961968efaa1472f5c5a183551471335e66b909f97ae2d0c1a98a9ca13b098473c423984722f22137d26104dd411e34b82b1208d38ae9b68e2aa13701dc2214fa5a136427201dc03b25b13a7e7d28e9e942328441b08a24a13b474c580509b86ce2c0250fca1f06ae2a22045c6e715510226045808910b9425627d8bf696c304dc5b0509381b61f42847c6e50dce2a7a846c23d06d2443a841c35506ae29fa0fec1fd051d41fe1b2836715d1038e05580e28a9b150c2a650798dbe482283ac62f051d41ce37c92bb0e4541be3708722a0c7366c6c9855719fd4106087891298633e946184f13a082516a2a6c54d1e253f664588729a01a1e143944f139e263f642a88fdea0ab150c2755041a8aa3c3c2aa8f0c8a9b1534820504781b6024a421c3f3108654ca820cf150aae3f6a2a6c5490a9a3c3a743c42b167537f66fe819f1d0d40de0078bf0a05b18b431a86a08f971f2c60c5029873e0e5468a8d2b267e30f49a44e9f88562eb262fc39f0812100462f4e1189ea2f2259ac6310c522cd434d4de19bc206240c38e109bc33a7c0c68de0a03b0514a4e501587ce0f8c3514d75873e0f341e08d74a0071b8c553498389c2260a7f7d10327411d6e32984fb08561d6a7f4c6e715393f8e15f82bd14e93f8668689bc8f73011c3dc4f49860a393a2e4c28104f217222a5d45f0a963c342a68fd28a97152c2ac8f148f13191c3c44e2ba86e3d2475981871c553e9621a8fa49cfb3f8473e81950332379273ecdf3033e39f27f0ce151d4a064c76a4fcb870a0f041d64fc9986e2e465c88d9a8b334514232c59908c93f167e28ee68b3316648524fc58316300a310cfdf0c423c4a770c1951dc13eee7d68eb5033e38b25c8cd8f088d269609789a495d714745c844af878a12ba16bc2d715d52e6e32385828bff04945cd45ab844616aa0ebc20303ad07862ff81e0922b0f8c48a463d8ce218f235cc5110d711246066849093bb1b9c4ee4fb98cd250ea6a0c0b11a813e962168ba29f1f3f7c78981851dc13e167168f1303023b827bbcb470b9a2da27b5ceed1d1a061c7024f498316063c6f049cb93963e9a78fc4471b352ae6a50851d15713c0e37685ff0e713bee5ea90a917b137b67dd8ded1eb53b7e7e98fe31ecd215e42b85949d83425484d80389d0b189c317828c9cf3087c6ee41e183c23f1273ac02f21f50b0e33582c31bbf4adc3444ddd837e07b264dcc9b1dbe06140c58e7899373b0474281971e21027604e8ec51d12065c78a409d813a05fc0c28eb6988b4dac40148cd82ca09ba45fc1651bf11dce19683828b33063c0c58de48837106ca159416899306ec24d405180a244e2232ce891e2a06846ff43ff841a081c78c43919e3e3d1a178c12d0266393a137c8cd07fe027673e818b1dc501460288ddd02ca01446ee8145013a1a0426484c707be059c401409d80a237740b28ddd00a203cc0a2810f01621c340b3874f1ed61dcc04e8c45193609bca208ec309cd09be04e8ddd00a231140b3853d0ad2200a04ec0511bba03cc0a2810f065a3774028874f0e1a3dac17885690a6a02743b980f3028a043c0588f4902ce1a0439c826f05ee1b647818599100509be05880f305d6088c36d8465072213942cd88be813b3774340809d04ca39d467b89d6813b01447b58ddd01e605140878681065a1d3c38682f1097a14d43b980f3028a043c0588739210602742728e330cc21b6c9b88efb04ce09bc2e490c285e303cc6ef94fb09ca0bc27b5cddd00a203cc0a2810f02be1f327a4c1672029186e30d8ef89e071b6c1a1809c9df70bac11192709bbb3774930836d1d7e15ac7814ebfa096126a5c9cb931e2d37766ee8efb0d02412c26480511d7e058c1ef88029e673a3c0c48f589bbb158c2b5817c9adb0e7c6858ddd078235b2796c0bd0186369a78fc3071d511396272941e9e0701449b08c9e9df7014429e84e102f9358e6b18f0c96172c2c4014ef186e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x312e625801114b618a4318869d02060f8c7b8817c9897296c00886c90d821ce408183e30c5218c434e863b0ade4a446254c518b1a162c28388fd02e5312e1368bab936205d2081ca5b0d921b0439c8103065a4c7a081ccab0c6218a4350858702062f7252dce17002124761cf8033112604b468548ff825a04cc64a4861807e09ae1cf8cff1b0e34546538cdf1a960834430935682eb18ec314826b073e0e542c390b282070e7c6338d14807f00fc13d8d068023548c008814314b6040c47f817882070044081817102861b24360873702ea247443880f101aa0eda0bac04902e9248e02a832d13f5247643880d51239040e0088103073e18a44918bab255236940b2897f1b1e111c6304bab8022059c4914b7584ca0e7c2c390c892470e7c47f8c5111fe004467b82650c521b04804863b0dae42dc9878d7b02060e7c0198893065a36844fd8d1d1942342402182031a1523fe00881030c5205c475e820b9b4a3c7a008c20b20c60044081892302f9082e1058cfe903301ac03284428417161c36486c10e6e162440c88ff22b61a046608893002205a486e839f006618ec314858d04da466c69f83311b4234ac10590450086312c5d58c5722a1004640c810302e6004466088de8023036c31d832d263e0cbc198862904d236ac03580110881206608188192552324c4918c5f1af9248e1cf897f1b1e1c643148b751b4a039422389231b15324e40c8ebd02061c647258055088d2066081881900aa324c7698c9099270cb402a816918b2499c4bf8d9113f5206608187190c761b5c40c8055065a42dc9878c97053e27ea4d8c39f072a18a42c6822123f1206640c95311af61c6436486c10e6e4c3c1148df72846478c6d08cb5263e350c4d88c929033224c67880cd19c9040ea9181031032050c52dc32d289d206640c817d14b61b243608737198218a4081863b212609a419693149033296c36485870b121b0440c41038d921b0439d8a5b0206050c36485870b121b0439b88ff0452456c21f8a230c6605d602383b682071b24360873b14b61b242c385890d82040c0ba88198aca1cdc47f822922b610fc69793a50c6611b4862410394b6036c36a86c90dae1b0439b88ff045218cc0818819076d315e6b7839e94b71b24360873b14b6315c0b3857c98af338c52d8547065a315a257ccf3195a12bc6774c5799ee35ec2c4858d20ba002c63c930b1a0a339c6708c5706e232bc0c4817f19a932be65782031961339e1cf80331a163146678840318a1338e52d81710af93386670820319c5334e68a82031a55315e1cf80331a16082c62b84031a69328667481351aad296e52d90da98b30e7c6aa840318b1248e4918ca094b715f40b487190a8e0e7c52d8d92992f0e7c6ab8c972652334a649d0dd0e320e7c01990e51a1620ec6938cf293630e7c1058d371362324a63ccd2121852b366738acd19e500fe022803f18f135ee1cf83c9079635ea86ed335267535f61cf8c619afa100c63050db873e361c2018c64a1972d2451f889d178d43266708ce918a224fc67d4ce7826e04d467350c58d821b2439d89731299430e679812b1959341602180411961082e10582051a09430624d8238935716bc4d550b3987a52e451d50ab8c6218a4855869ca15b01ac03492c2a15754fc350448b891653b2816c67721451a567588e29033e3ea2347c68f0d29400620e8305200137c609481331d1131a658b8b4c94af37c452b42d185a206340c18df28bdf17bc8168c6884b7096c76e45939e8a164c75250a79f2e3e4c2aa8f909bdf01f46f750a5a46e2f4a851c6a325421a826b7c3c1079635ba2dcc5b90c09427e73b8e80a113082c8aa506984122d9a823c20d042a3cf272ec02f00663972816cf6f20030c2c7a04fff98324cfc56147d79e5a37846d845ef82521f5a23ec5ef08f9336e3178cda9f7f40b4a74952a999f1b6424c4495892a01346674e4b873e328466c93291b151f5e1828c6889cb13942dd87d69c7304bc0998e389c7f12ec25c808094ab295471f82d91c953a7e65a849898633a7c6184a93879e1672548ca910a8e38ec5494bfb8296130a5cac3e70d952e3632c8fbe90af32f41bd452b8c8a215a290c52b0a4a14845c6452b972a14ac5fd4fe38dbe5402209c51f0e9219c42094fd78cfa51da503cbc9001e2be211dca2f001e281a0fec23b03f91c8636f8720991b0abc3b94727827a4aca2dac6df1695104e1d48581089e42ec6468727108e02bc11588690b6a0a52117c413045d2b6653d800f15b12c5e58b8bf29e23003c5764effa1c62eea77bc1e328b13b961f6864921593b3e3728b44872f0aec1cb4ea1a8ce0c042d84e978d9a1cea393c3f321121c9a2e0c6490b8118f61d4863c98ff0af463f4e4385524dca2dac1ef0b6938ce85e90b90caa28ea531c5d514c538ae4a683829157440c4558bb68fc300fc3f046cb8d861b2c39c49cb93963d62709c02f234e31c26f8c20704223cfa42cc8591ef1378679680bb1bfd226e10880bf113513961ed93530141040608084e49b5300bc0168da8999713ec637cbbd09462fca603cb4b09462cfa5d1ce431dc928a627d8b4c9117332c0cc8c6e8d2f30ec7198d0e88fb11f434b425b84b63b1232bc657046646ba42ccdc71ebe398c7c888591db5153610887d888fb11f42a6469788fa3c3a2fdc2231bb9) (ReplayFast.packedGroup 6 0x25601f80630c6218a404a80a9030700442c38589076e181204ac6310c521a8400887cb1b3e361c2a98cfe807f0884135803f02da05bc1bb893504ca330449f403f844209ac01f8171198218cc625403f812a088449a94cb04d6330403183e9198224d499f94cb1a5e35d401f80110c6205a441e926115864b8c0c1943c812b08841358cc118a21b24110863106e21ddc13583b9198234bc6ba803f00c60254a888172812b18c466085870b1a302c0b4863b25c6174492c820f012a33fa135c221002218c436b862904d605b41bb893505f24cfc31c869b1586368a135c6290d824024110826b0c670a7ca56426b80c6088444b863304d605c43988c4a84d71cc449a94cb04d520f66ac8cfb1a92344c6528cdd112623fc1068e128e63004431886d70b0e1624aa08605261e507439894ad02e20bdc4fd8c588e631b5c49a82f9267e2a72319c8970442018c3198c5106e218c4314869b0c7647b4a56463b9b4600441cf83950dae161c2c48c3d05fa296c560463380221b242c385892a821814987837110ce3bea135c0110c6218a413543e9a4ce24fa1dcc0e107c633aa1dbd53f2a390a560978e128307007c1db93550235025686e839f0066224c3c581830f46326404a8cd4844318c431480a90c52018c00886310b0e162430286a128e60f9484d41839116060c0c68c6c81531a740f5406380c60a540548cc10ade15cc2a3817104422b341be8279020633fc6978c57007e162a110ccc104410a5603180a90ade15cc2a385870b1a07ac6978c57007e0ad415885d103ce43741f440a980c615cc00881eb21560e0a031d0db02e2018c314863100221b5c2c3858d0152302caa082fd0d363ffc03180a90ae20dc48f68da1052902a603186290c62158c2b8854700220e7c1ca85870b12163494f8605123e0e0c0b480a924b24c2c6b48c73130502a61c180110b12161c302839f072a247c0548cbb20ce0ee46b48d43174e247467f40638376018a110ccf71895018e11080630c7218c431486328c7300442c3858905521812319c69b03d700440f58c1880c7018c31d862904da2eac00886310b0e18a42c486a10c0909ae34d8ffe83d700442c3858917b607aa110c17102d2161c2c6822118160a7c92c863306fa09e4639826a8c67151c92c85870b1a302c86e8d7b1b4231cc1f4c39f006633fc66983e88b170e7c01983e99126342a110c57b002218c431d85870c52162435080630c0a088492c8da1051d08861cf83950c7618a405480ab04d232ec110863307d2123497a41eb8022161c2c48ac480c7004431885870c521624350860519564c645f6401180c607ac032858b002215d441e41eb83d618a46d286390e62317c0f58d7c8e6307ac0318047009200440b08ebd088e1cc231cc1eb073e018c2c5804d0092004431886390daa12d42b5897309d245045fc890d080236020f5c0630d9218c431d86c103d6216439c8cc113d92166008816f03d6162c53383770c52018c034863b0b0e163413681e7127d07ae31486c12012162c31d86d70022058c85b81eb00c625040b7816d073e0e5442c82f9126a499c99f890911820d546a8473199b232fc0c98c8088db311c026804912e625fc3988cb8841710046c3417588da25ca031c861002205d436486c111be052448a820b0022237c0a481750ae6037c36486290d82402439c806328f1237ea91820b802205d406f820b07c62532105c011028e05d406f887111bd05d60ba88ef1b1e18a410548ef8022162c36486c103d6262c39c885986ee00420f5c01102de23bc31886290d4205b42c6816f0c7609b42c386d705f207ac99f81630ae22a4442c48ef8c7618a41368735136224fa2c5c6c90d82162c39d48618c5236940ba8b908b1700441bb80110c6218ec1b98da1051905d60dd80108207040c10a82091a35040e6a482071a51004608185870b1a05d436b801105ee302c31d89d7234a52b2008c58b00220064a16810324b605d42c5933f11de218447c81030d921b040ba8739198210ac6c348618b16004447785891206013425a90ef11ed162e08186c90d8205d439c801107ce275c63088610b163f22430c6d705f20bdc0a2911e8b17040c92d8c610d921b040ba8739198218a480480110b1216342c58c6709760514283920f11fa2182633c1030d921b040ba873900220f9c65e89d698c3040c36486c102ea1ce400883e713ae12fc65e47b9873e0e542c38589187a3f820bac32d0d8218a4804817518c21ee498b8b908f73004439a817519ee1b040a581030d9212d425e87b926da312c0b283b698c305d4008873518a333dc0b88c4b84ca24fa0bac32d02e92dd63198371193d05d60ba8103189634e249fc39f0b0e35746d18c65127e34520bacc4b0c521b040089009020608940a58b7507c603842b78bfb1b5605d25bacc4b0206496c31486c10022402439a8da106e2083c14a8b7518c205d47618c5098c3224c0088735073e0e5448f80330b12162c2a384b5241e350c6b6891d024e46dc64542958c6218ec92c829498970a7c0814a5b9aba329c16f8d14930733fc48e8ca682eb141c628898302e5040e00886c90c6218a43608c4b14b61a7439c8cf718c2040c1f1929102e9318662586c90d82296c39c8011073e00cc2c4858b0a8e12d49078d751a86368464e8cff1126342c093936d198d)) (q (ReplayFast.packedGroup 6 0x14045e341eb876607ac1ea850109e6412c3c98bc915f22ecc24e9501178a229c389867b232214242e08b78876707ac1d9850509e6412c5f983d5160a1bfc5de844f0a46045c8678845224e20bc63b91b1169a0afc1b084d30e3a0c3a1d9c1eb0f720ecc58083d5238a1e045dc86ef16910ece0f583b307ab14dc38a91910af616141dbc45f07ae4a4c8299498876707ac3dc91b10e9e13cc89c8f9f06da1af438986310cda0fcc28484f307aa10b40a884db108e212441388a9085e108c05783b70aca151c16795270daa37e46cb816716c60eca1eac3d516951ee682581ea8f030dac35d908a8b0f14142808bca83d7141428081eb179607ac2808bc70b0e07ac28084f30f021ee43c99501113e3fb43e585090a6220f41af819d0322068c0d28ec522923a2241ed501113e3fb445e8b968f97538496c836516b91ee63358b4106ca00fc51b920307591e062c381eb0a0213cc8e583ac8b0f07ac2808bcc86271bfc91841eb8a0a13cc189858703d60fc43b4cb4d160a0544aa841eb8a5207aa2c3c50517ee0c4c2798b4f160e50643e582bf02a246e444e8353148a2aa4a7a908117c507ae0f591fe8627140428284f30f720c4c8e5876917de4f84580858717d91da61f8866b22ee2154294866b107a50340f58769160a2fcc459831d05760d9c1059127107e31744ce946703de172ca8b878090ab492c5de81eb17710c4e3dc84f30a8e14145fb8bf113462fd43149111114e227c86690d1177e0c4c5f58717170e149c33e85c0907b14a455181eb154d1ee63dc87110696463c8f381530d8a1b6416882a5054e457439b83311d3d1f2e2938b868f7314048c791e70d8a1b3416887370662027c2a291748f032fa40f58be48eef281c5a0423b8476284a3a1c3b917d91816422870d25a9134626886048e0f1c1c31e473186ce118a346c6e517bd16662cc809c8017002c346468f80161a3a393c00b0e4d024e00580928d23002c3484277801609da12fc00b04bd1b6e0058a4c8137002c04d428580160a1212ec00b04b91b5e0058e1a8dab002c4ac46c980163612360c00b10a91ac600593ec8513002c1444699801649d207ec00b01f903d600580f488f7002c23d46418016190231dc00b0db518e6323835c8c670ca41958a228c632bb45c08b77170612745bf43ad978e2a6c50d8af8870b0e141d646298dbe2fd2304c8e7153518161b8873e8ba31a9ca8041218242047c00f8075016d1636011802907ea22522c5c36725f9162684891d68b0f194c1b3907889cf148c6114493a022327a189c6df2a02229441f88a7109e191c37d83131f7250d4a338043040a10dc24944af8a5207aa24ec6df2a02229441f87450cd217547508312892704dc549446d8a521e221f4c0af24210f6610382a0846b2e2c11a43b9960240dc5a443b78e1254021cfc5d90d8d0cee109915485a31b1474b42c786be0b4214ec1bd0d3109aea8689ea84cb028c6f04221857e1e02054c07d0151083e09b8e3883fb19f40fe420b8dbe400a0f5c4f9212e435c35383f10d6235ac26b41838ea2139a0bac5051829040e36c82c6815301fc51540638a3e1d0a01fc65506750046106905080170044031806b00ce002c265803f0c521b043af8063007e002c2364063807e30dc0ba803f1b1e002c2234033818a0a72005c1bb007e00441cf83950b0e16242c6800b006601a4025804d215a018c67a8c4119f626dc4de8ced03ce4ce427d89d4812b16444de40638066018c0088033215a01240238cc5030e3212019c03f1f92002e0058033015215a4081839f08123194019800b002242b4314863100ca01340358445012a1a72081c6d50d92127400890ad009a012c024803f0b1236646928d7117f226aa031c019002e00442c38d231332173c4c3403380160e7c024804702ea100463e8cf08017018c019800b02ea040c31486310d3a0ee41f18cbd028a24d4487826a82070f8c1cf84091ee23192031c183006705d4105839e801700fc2a3839f00661b2431886290aee15f46978c5703d63c9c21e820f0a6e1ddc110936d001631e498e80630d3a41b413c93190206439441d858b095d088601f857d03d63c9c318891300c64b8a107c03f0afa363c2bb8d2f0d921b5410783d90a89083e01f857d1b1e15dc69786c90daa151424c8177189205f20bac03f1b35018e00883b6807f004401f8063281e00fc054cc47002242b4026804b009216246c98cc71a1a2c546bb40958096161c2c68c0b0f71018e01f804d0092004436486d500c61274a00817480c7004401f90ad009a012403585870ac6159459a8c4700c625cc5658d311aca270a031cc47002242b402680490b0e16244d689bf139e1824565403f94be1b5c36086d5007e1b2403181670151018e31486c12012025401f80630d921b5436b86c102c6099204ac20f00c600fc04a822107d208841cf803319fe329c6d18c65112604b41e68c4b24b652b416782451a3227646d08d2a87d324d4625426b873e00cc67f8da31a5640a444988ff079a1f044ec422180220e7c1ca86c90daa1624aa08cc12a7632441ed8bd10926515c5da83a916f5083e04a8063007e08843608761041d099699185068443161c2c68c0b0442161c2c68c0b0c75088636b82fd002255046608c9114b62a72107c6d70d821b5401f86c902d202a699180630a0d) (ReplayFast.packedGroup 6 0x3547af855b079e047c2338cf8839f25c40e7429d817202da0e7c13f1ece06148228eca839b049c0968e8f23c239220dac1b5039e1cac1ff41b5840e085482393071ea102166e28ad71b8a02120acc563076d04f621f82b2806f12d438880370da61b0c61c873f027a1a8c21e843f129904f609e84b5006e1cfc11287110da61b0c61c8331076e288c318413d896a00dc39f8377096a00dc39f81470d4651ac21e843f0ada32dc4e9813c806f180401b8603036a00dc1f784b502b207342be4159806e12d414e40378c02180c25a81230092011c00e801700ca019c0ac872507f217c42b68565001600dc4d082ef09f225ea177c34714b20d1417745f1896a06ec2be84f307de1c940ac850913520124388804d093211342f886a506be25ec8678849116e1ae6337898c8d4b12d40dd872500921c4402684990db2019c03280470c02180c009914d05dd1a6e0248df88d232d1c59f8b4110662cba318c73f06ee15f230ac1bd2a3516e682681c720d651da2d9ce05060e37922cbc849244d11de187871d08ed13b60a68df881fb03f4842446b83023b42213c4a30dbe16ca188c3b70aed0b567768f4f031e07a470242319f863bc2117c22f05aa0d5c1a98a18845f2d7c5298351156d05660248872820708bc5ec8159153a040c5a1823117ae2bec1b380552086463c5ea8bcf0d8a0c744ca93ce84632bec3aa822f17b2040c5a1836706d243ac5e08529088e141c118422f82062d0c825823d21d6210443a8bd3062214f20acc10323962d0a081c33502b22a741178bd315f6109c5ec8efb0cd601545eb925f0c2a22c451c878529ea2f3c8cb84f30206111a213c427221a3e7c89c871317a214245da822d045e2f4c3a5902116f5109e51c904b02b22a7457d8361045e2f4c8868f9f06da53d46278bb504d61c4c5b785b91d450dae0288c08845f08bc5ec910d045e2f641b58159153a09ac2138355051a28e2213cafb25922ed2117c42702b22a744bf832d05521dcc0db8fc3045e1cfc03d84ec884f1d9c19a8efa86d72f5caae815982b20cd41b5842702b22f641b282bd059e3fa41a98b88884f05645ec870515f50dae55e8bd682b3443457d8bb506c205645e98afb022e0a3451c92d10ffe449c825831317a90a363a7828c82b3412c0ac8bd5057a1d2c7cf910d0dee1c4c5da8afb17a216042ea846b111e2dea0acc36115f5040e058897f065a2cac6a0810317b21c3460493990e7201441f38bd3092e3002081cafb0ece25fc1968b2b1a82345c058900f17ae1d449e8836306d61b642778159053e53d435893ff179e2f4c0e886e525fa22d44fe85950b2e17341ca8bd10206150a1b5c97f065a2cac6a08d1701620dac1cbc7110d910dae3b3854286232bec5ea836b16f619b44bf871512962a748da8bd70dbe1bfc15d831d0c62229c4528827224e20fca8c94670b962f44a2988310cf64a6c1cb81ef07461df428483111782067c213463197ae4f447648757147243a422345f98c9251722ccd043245228ea2c4c36d23d90a361b6828c8b0f47846fc457b8a3a0d941a9806d12be227c458900a8a4b13dc35c45218caa52c2276d0150cc911ae434889910da1fbc43286e3063a0c4c235888889a7175441944d18afe176484c44bb8bb24b4a25bc4b90976215a0eec2c503b912ce1bb8c9e8767195485c422f81621c4419691e30e7212ec6c64035875a0edc25b84b30ade027435285cb0ade4354321948909da140424f84f307662fd4117879300690ece36f83b30df245821d9cbcd170e149c1d944bf8b6a43e45a9446d99b60a3a1eac21b284d0eb61db8563013a3aec8db859883d30df413f838281ff1a8c9c0838281c7062c76f409d87aa07ac04e84bf097a33348f3409d87aa07ac2b191430a020f540f584bf097a12d42b7856309e6038c0f4809d179a0ecc2918bbe813b46dc2798465013a05340b3913d08da03fc80f83ac83d313cc1ea81eb096a14042b784bd097e038c7d284d117e1038e6669201046625340f480e289a3148486541e9999a3234900872d0e660cbc69e826704da18ac33086d703d223cc0b9449d9f5e3c040c58ea488bf1b945ee40638752018a1eac3b7097e12f42b78cbd1c2e1a921dbc1eb039a0db4154837e870319642fc869a85ef196486a41cd8a0a07345fb81cd03d6140428284f317960fc42768768839b0bdc0e681eb0c5213cc1c084ed169d0e06583861f076e291217bc2f703d60e041dbc65d056219e41198b9f0f5e556c1344381839a14042798777045f0e041db8b0306c608ba1dbc00f216a2bb2117ca41170619541aa822d0a4a08ba1c0d0b5165d00d65ae8b0f006a29420e6c1eb0a0213cc17b81cd07010a3614694888703335c1c0829d29110e0633c82a926e6423c57c8b410c3e28da0e6c1eb039a0a742bd428d8d62238c83e41cd83d60bdc27985650a120edc15486a30be2180c2e590d50c86336c33c8b8d2912048c1ea835f16361f341c0828d2106423c0f781cd0eba1a44453889f089a21a4866888321762dfa1eac3f107aa47ec22f8b47142a29fc2c4866e87ab0fc41ea845f82a2227426d91dd14110f565a38b3f22d219ba1dbd48907672d3ca0c8b4f113a291209ec1230e2252641db813d0e7e21ec1c6800a85ef13b40f5429d853a10fc21e84d11c5507760ee82f683d70ecc2c383b303d6))) (q (q (ReplayFast.packedGroup 6 0x13470e804b1c0a06ac076811f1b4e4c5c6ea817d024e38640968209040a38c404b84031c4a001c4f3856f1c5104b60268e1d1c320f0402486931bc9047e076811f1c0201a400d81e5009638140248de504c2025c10280c9025a07346ea412d809237940268e1d024e38641e08014824f0074035839a823f01246f28127009a38740258e0500ce01a40188203025a38640da81d91baa315408f82450f4e06e44be8e2483b301246f281cd82ca07b20dac04b1c0a03b40248de51b4e095462a93171ba904b60258e05040600c40248de5024e013470e8005078204b46d38f2d04aa1e2c62a840914ba3754716932f02ce37ca096c1b5025a37520dac04b1c0a01246f2806700ca01a403581d881db012c70280491bca019c032806900d603b46ea81b51e5a032404b81cd1c02076662a82451b55073600b8aaa836b0b3c0248de501da375408387a7101a1e6c3d1802f024e06ac0268e1d0096381400e800520d238c40e68e0103b21e2c93b8e19036a012c7028205012e0384704804d1c3a006c03481e7181609146d38085000e4f1c39a8e2883b3013470e801d078249dc70c41cd859e01246f280ed1baa041c3d387c5005e049c0268e1d009638140338069000a080c0e1890b03b225f48728da70b1e38941e093b31c3103b616780491bca049c0708e09009a38740258e05003a01ac1768e0101da04b46d382550da20f041cd8e18825b01240d588be81db06ac79681650d35038602580491bca16cc0e6831f01da03846ea40ed80923794076816b02ca07b46ff40ed9b4e00b40e6804d1c3a00740768265064a0f1c1e08e311c3249dc96e8e010b1e04b2192c31f009601242d98e05040e379409480050f1903b618f81cd009601242d98de50252057c6f980ed02321ec43fc906106490c7e19b831f1ba90cde1679316864b065404b83751c2907b60bf8df2839b01246f2804d1c3a019c035846708e211cc7148e2f039a07b218fc2db1c1907b60248de5009a38742388e2908ce012c2d98e05040e04a4033806b03da1fdc2638719064907b60268e1d1c4a0f0c02580490b6622ec6f284731c5e11c47148e05040e04a4002897d21ca37fc2b589210866245a0e6c569098504b60258e05040601246f281290b6604b46ea9317059e4d243e087f3064504b616e80e1866e17fa003c201000e0814704809707ca03845ba4007878a081c00282651bfe04b4016878b0f92297487287a7276a1e446518e01000e0b3c11180a7048a16ac0f68e19036b163c1cc411f85be041a050c2f90d9a460c17d4097823e025c77780a11d1e06d47658dd7032a065c0688f591ece234c0e6816d05df0db480b8540839b392404b8eef014206d47478ecb032a3d641b98f5301da3d5c16d82ef039a4ac2177c0971dde02840da8dd71d1e3b2c0ca8f5906e63d4c18383fe839b025c77780a1036a375c7478ecb032a3d641b982ee836b025c77781611b720d1c7b281b5080a3d7a0dac0971dde047c0da93671ec106d604b8eef02c236e40508e8f02be392409283471eca06d40e68f5d078a11c467c8837020a15543d087a71ebe1eb49df927b1c0e067c3d9904f063e3d4a0dac097036a3bba0e6c1cd068f025c4e641cd812e3bbc0e68f65012e3bbc08f84051ebe037c1eb8442850700849bd41b581423a3c07680e705063b2a050c13b208a02847a98ecb06e60d1a050d1e11c923b2c07481b51ebe0c5c05083bf07c60f947b08957106e119c60f40a19d960fe43d08817036a3d7c06f813b0092047c04085f11eb602849af8467090e12147ae8f670756107c9d48e06814317c47ad813b009206d47af80df01023b2c18b91e11c9203a47b083cb0236307c00f8467106e255c11180a11e3a3cfc4bb8245015a09422f8c13b20a60e6a1fcd1e11c9231c47ab41b587f2478472481ab10b63d4c7ab83451d9631c460f85f1090a3d843d5882b091a3d741e28467025e12ac2aa8f65008a012409d811b004e007c68787a70f3606dc0b78db9018e021c0538e13080609140da8f5a8be304ec1a28ecb0236007c7b3819b26ea381a1fcc3451d960d1e09d811b003e3d640db8199016e381a1a2c13b20890ace1338e711ce6195a14ec21516cd047e0dd811e8507057c72441cd82c236e208fceef012f06ac08f8dd316d64efc7af80971eca0fe42028db8812f06ac08f8dd3012e05a46dc4097823e3a3c0d58dd316d6062c7b381671c923ccc7ab84e1068a0d1c9df8f5f0566025c14e8041039a18047b486a30be2342c87285470f4e041c16782df1e3a18c447982831fd518c621a86ba8c03047c0d58dd302ce18047244603a4ee00a49de4601868a06ac08f8b6b1ba63a3c9df8f5f012e0a740e692730f461ef40d885470ab63d840a58735293a370a2f8c20907ff0a1c79f43f9823e06ac9308b6a868b06ac08f8dd3068e0d147a981ab023e374c5b583471d1e062c7b393bf1ebe0acc04b829d008e01040e69261198636e47b2816709c2392434b8f57207e1e9c93f90e51e3a295c10a81c71ed24ef46e14347805e00b472481651b710d1608f8e8f03163d9c0d58b6b1ba6025c14e81cd277e3d7c15980411e66342c177c28714ad0ace1e783c307923d847ae8f5b03d312048c041cf81f245740f4411f823e06ac8ae8382823f03e476581811c0e03c472480e5003e073c7b080b700ea) (ReplayFast.packedGroup 6 0x5c2b5828b0026253c14f814d06ca236c43b9103117200f200bc00700ce005c3818069003606ec1af801d129e24a408b800f057e2fb420f89cf0cde22cc4589127201a0c3c95a83172402236a00ec35f002e019c025804700de0aa433c828f045651ac2e5803d116a22c4434900d02ba223c05681e7168e0e2c00e857f128d02b603388d91186107c05641e786be3f6401e415d927623248e48916807b019c00b870300d21db2003c0070d0200f2035c66b1bbd0196034801b0376019c023804906d201ac3988928802f006c0dd80470092119400d80170376011c024806b128613b4032406b802e019c3b390eb0a890196003806500d6111400b815d11ee019c00d81bb05521dcc77f415d802e019c1b2804d135e01a447d404d809a006a034c01703cd00661b28066802f012400b8047003606ec2324017802e06ec00d4017803601a40038019002e15a429984d7231e05720f3c52f00cd02b6463800f11b901be11982a30cf227b2033c067135101a6023869a80cf0ffc034404d8376019a00ec04d00960072034c007007b01940358444803b17a42e2401b9032001e00d899100d200740378047000e013402480ad02c639f474d83731cc2080c01e81e7060e11ca101c43512c102b6023804908ca327c6fc83690aa900760dd801d12b5019e0338065003214141fd9509208101a600d80ad00d2080c48b8117221a2572101c04906da3a92056c01b00d20134023800706da02b2034c35f00d226ec56486c080d30d7c9f9804d00d201ac564922b0d7a1c54386860d2012080c4ed89d512da26bc17b89e4840701a49f9806b06be48ac386860d137619fc3a78ac90c8208cc38a804d008e012c145829704060b344a78b4712a2250c17bc5d51af10b361af804700960a2c4dd867f0e9e2b24320823324561c3414b93f3059a0d8449542cd85ee0e4433882cc87230d5446842f7924e00f418581e6859b298c1b089288407259c4b2896b12762324334835514c5006e00d856a83cf011c003804d0092448c75440ad9f4e10647d04095809a11bc4ea8581006e26bc1c588b51575006e00d804d008e142420d403d808e001c026804b1e8e10647a5401b80360db44b78047009600741ba867908d90076023804d22f6001c0248d63030e1064754401b815a006c4ad865b242a410c3ac806b003a0e7400c8067021e011c003804d009600f40248095018210643268ea91e8e3ecc798812501ce0f241018790812b079c00e806b073a1d647da80951e69079e023800700ce0134034806b0cea0b3419984c708e616ac7e64095809a3ef40238007009601a4035860b1faa180404a401b815a011c003835f009601244ad90a1116a22cc458883f05ee16342d1801b03ce10647578f4b060e24ca0f3c04d009601241c8893280371be43c289fd008e001c1af804d00960124034806b003610542e5860b0e4219d416685ab08320f3c7a38391040e22ec0f345ab809a012c0248fbd1d5e3d2c238891a882b013402580491b6e17144c489bd1fea079c7578f4b060e249a0f3c047000e0134025803d0092030420c8ea91e8e0e44094889080371b7c4348747008e001c026804b00d201ac2d6860b0be216ac3008fbd082a5224719804d0096006c034865303ce28eca31824b1f11180620c85af1e9516ae2d5924c8be3173c3cb85ab88323f522d1c0ad05ee0d7c85088b10f0a019c032801d00d201ac4f289c3232e13cc86a865d073a36ac401458d86be42844588785116620fc45a89fd0ce6011c003804d009611cc2c689e5138642f42d189d10b8a19d42e5941d06e2502c46e824f012d168e034806b0b5a182c409458d8df2168c36f858d20e5168e026804b139241bc88385cb0b8a27522c6c5cb102504663d68795251e0462239cf7908323dd2056c04d008e02b420dc41b12b502b605692f7134102b6026846f06be1ae445b878711621e143b38473006e151401b8501003a01ac1cd804d08de16342e586a31006019400b82b1015916364c6895b1cfe25ca239c76708e61d9c3aa858d232e150c00e806b0e4a0e6c24f85a3020640144b1458d8a0e01ba2b5c04b008e53422aac019002e241a26bc04d00921b34667447389e601ba221c95513ca003c499443386ca44ea20fc70f18350ffe33b93f3008e01a4154836d22b10e26336838887f305e4a8f817c877b527c7cc43858a62149c6114347845a0d544558338866f2db456a835114c90c96026858d07790c7e1e9833a85db19b41f6842d08450a4e27d9113114e227c45488271fda1e1c8ce41c78cba0a8ca9681c704d109964f7835514f508262878847116a316c26b41ed8cfe0db4a6241d98266032445041c59b2e383c0e241cd82a2489c40282d28373084410a8686836b3c046f48ed481fb03f424491b6825b14e402840e18b96127c8e74085865a30ec0af91d4800f38340038dff010a05840708e090092049e1b98e7c810b001c6ff8da7010a05b4716812708123862042cdd5024e01246f2804b1c0a369c0da80071bfe0384704812d059e02141298377012d04b60248de5009638140da8e01025a1d62042c04d1c3a38641e080491bca04946d380e1020e1e843d387ab102e1e6c406882b010a4cf47148471095a0e141498398836b095462a412d9c3201246f2812501ce013470e811f8b1e03b65248104800f)) (q (ReplayFast.packedGroup 6 0x8ac02a82370946040c26a86450afe0964335874705ce10d41f8820910ba207c427841101de4b4c12485d91481135612c84a30ec6015411b81030cd60b9c21a83f1041213545ef8c3f126d128e25187630205128e11b825900aa128c3b086c5231d128e1f8854705ce143c5f686f906962c040a683671fed115637186e1153d004e2ec801325a5104ea6e83651fdd0fae2098b4682b3159c0ac4321a97e1a640bb42aba0960aaa173c4f502050aae22a82e716960c841f5836d227244242848535168e2d9459d8e8709460fb415544bf86da4fd222ac45508f30db49f2445587d6119c2818505064b14f489c432186420fac3aa82e716722b9c3858467064a2f5427d851306da44245a38c2b0c0e045c4128823105e1e1423c86ab22210c9659c8ae708ce19fc3ba85350e26045c2968c2b1d6e3f1c808832486431d5459782e707d6109c3ef810285cf048c5a683eb0a46442c1f58b5d16e22ce428f8467097d0aae17387d316d22db432c884c816702cc22a422baa9608aca8481c70cc622bc3629228845754240e390430456467c7fe9271147a058c155422b86d2071e11584df09ae071c34086630246403c02a8321226a1b745fa8be30bb227140e88c31170e19b429544d789be08ac5a781c70cc6135c27a843507e2192414f92130146104440e90cd244d13b6a23817887ef2d2c17083eba21a2cfa164c3651ca108ae02a82c9169608ac55f812304d3101c081422b8cc6071c1648503201e1af436186eb0de20c8426b8bdf1696147421a8645154a19ac3b383650ede00ec45a88b10b961734427900d0d120a5c1f584ef029a44cc115826904da0bfc0b083f72a2e2f9a1f5c635250a0bfc2e18be685930fac80786f109da071c2ec866309ae0b2428e94e087d7198c09183eb09ae071c2ec866b204a0b2616488b487d7048c0e3866b0cc6135c8128123116a0fac276c4ed16890fae0e3866b0cc645cc27983eb09ad13b60078afc838f198c0e384d78642040a15bd2e307ca50720e3c2b70cc61d34158922918ea19e411986cf21aa09a45688285038d0ade15b851100aa2fb4a8484f307e2135c5a482370df22c041b38ff7029a47da26bc663080e07b45f840f581ea043a222c5850af900fe1b2803e810b0cb4042837c856f542c09142b5837a1a8c2be82b7056a00f2221c4f507d70fc421a84d4851b28240078a408247135c5e5828d178e048c081844316f210c41f592d6851b001c5e6825909ae2f2c5a0844506aa0a3451b44458246135c22184471f2d048e26b8bcb15f2048c2228793146e195412c90fd168111160038bcd03761622091c00720962f32003c4ed04b2135c5a0844515f2048c3bb832d06c62f2c51b8007256a2f1c88188b925f913b612c84d71682111457c81230eee0cb471044d789da135c5e644ed888653645e38055179245cc5e185d904b22d049f28a4b2a120d7c54d94d7146d135e02a82590eed110e12c84d700aa110c3bb8bcc8887135c02a8bc904b22d048218bc315f213b422192fb27ea2a6c1af880888872be426b80551792410c5e186e10886040c5e385d922f22f1412c8b41057e1d2c334853b110244342d88bb289db135c51b84dfa50648a226bc507088709642828443179a1ddc5e581bb0139110e5e5825908862f2404e870d0ae2478c0918af8888713cc12c8b410dbe110c5e383ef15f20eb430f85730f9e28da221c4f30d02110c0dd81ea8887127c02886fb08862f1225bccdb07fe51aa236d1270f69096612c918f0d9a3e7c5e6425986d2472c3a9825923962be48c786c506ce12dc5e583690ea6195423644b7953601543b0904317922f1c5e1831d132911b65bc8af915361b9c29893eb06ae096651b829f04b2498415943eb8eaa111a091cbcb15361b9c5a0835308da2f34382877706c61114a528bc7006e2ecc1b1800f0e0a2a6c4ba89790cf217dc5e1924b022e048c51b822d1ff6535c890866f0b9607bc77a8bc482470aa433c80371766048c32e92e3283a1ac44e385cb08520fac5bc863d178911b65e58a9b06c21b9c1a982bf20962f2437f831d12be1fa418681ef189e148451b44459796040c222806d113e111c91a44459796040c2bd8a9b066a0d5451b8445116a213c3bb846d0b7e3dcc77b85cb178e14ec5e2446d82062f2c22288b10f0a137c5e14445a7ba2be2221c5372321107e05690a286730afc19c441b81ea5212003c0070c29056600381588623001c1884231800e08c201ac0070069106600384b68703001c1c04415800e18ca1dbc007076d07ae00381ea875b001c1d6409d800e02721ffc0070d150fde00390c0873b001c71f4391800e41b211cc00704710d360038d0e868f001c48c4183800e060a17bc0070cc906f600381bc859b001c7e142af800e32ca151c00713150a3e003887084e3001c1fb4241800e0902101c0071a9d079e0038d3282bb001c68f40ad800e288a04fc00727610256003935a8103001c138406f800e0d32034c00711f9019e003809e80cb001c7f3404d800e2522025c0071999012600382ae808f001c3fd403d800e1f92015c00711a90076003802a8037001c0404019800e253200bc2bf068d004e4888880800f019c00d804d000e005c00989db12aa01bc00c896d11c2110c1168094802f001c023908d00c9004e003801b0376019c02580470092) (q (ReplayFast.packedGroup 6 0x65c0c981951f3238347c3856d02da234c17740b9809e05b47cb80b9080a36fa079c01f021d018613f828700c2025a072c16d1dd5035e0af8ed08193064c28740bf82c23b4205cc16b009d027e8c08f8a811f009c30d404f804e3a6477c804f004e059c7cb81651b7e186c9df8065880a3e42027c17f1da101161cc8ef8804f009c77c804f1f32527c0c281cf1da1009e8f08045004e3e44027808f00ca3b440b081631b7e10147cb40659f2639542338f91079e3e642a7934c804f027c05c8ed1011e119c0228f930276013c7cc816d02de39546df813101d246a401380fb08ae3e2c93480c9079620dc3d38f6d00ca0be405f94b3063a019c47a9031012d02fe0228f93013e04ec0b68e55026205bc6d48dbf01723b4406f808f08ce3db425680111e5602fc68883bf07ca07dc7cd40bf9eda3e4c10b821f04463d0c04b8f9b2966010c06283d320ed027e05c808f009e3b447cc809f1f2d02e60dd80451f26013c7cc81631f2e1524081409f829a3fcc267812280c308147a14045837604ec6af808f090e122423f8f8d00c20f8c06f8d11040246a401380e501f603c406b8e551f1639740798f6d025e02e41ba8105012e0f0402287a721ca027c05f90b081733e1c05c837a81e70d14768804f1f3203261b980c881733e3411282a31b66086401585c71eda3e6c7a1905f060629e2030c04f1f32023c2438f8d1f22105c1e18345008a11fc24484670276357c84291e1004e03ec72a802f01720dd404b80cd01ae3e2c1d5881b06e63db4032812f00c1035e1ef94311ff2132a05cc0b91f3103260ce8f8681733e1c0ce8ed0811f04ec08e8c831da2013c7cc801f26ea066c706404f92e2013a032cf6d040e084410a820d026a3d0c7ab8f9b1e5603cc7c5404f8192357c032804f1b7e02ec06380c51c1a3e447ab856d0945013e032808f009e3e32047c0c9027649849cb8e0d004e03040ec404f811e3e2c064825d1eda1124032816f02d63b4472a80e91f263e5c0278f57026e04ec07684010b1e3e4484e80671e5652cc613408f819209747b6844900ca05bc0b58ed11caa03a47c9804f1eae4eec3d5882b017204ec6af808f1f22429c06093b71c1a3e6c1f081f4811f15b412f94fe809f3954027805911363834047937480cb3e4c06480651b7e05ac2248ed11caa03a412e8f6d026e035c7c68045078a1e44108820d026a3d5c7958f8b023e427206bc4491da203a406480d704ba3db409b813b24c20a7400287910402085465a8f9a80cb09747b68f93026e032409d80651f1a123414e939726da009c0728e55248e3e442018f8b0a4204d43c8406584ba3db47c98137078a00b402281d721ca1e9c2248ed1019204ec9348e5526da05b4233806483af09747b680c90276084410a81351eae3e6c1de80671f2101967cb8f93078a0114051802d1eda04dc647859d081248e43cc90a71f1652cc99680df03ae01941118250895b080410a801b07ca3e6a12ec0c906e63e1c12e8e0d08920664768446b86ee3d5a224c34501910ef62018f8a84bb03249ba801f22b90326064901101924db477c8ed1030252f470641359eda083412e40c99df20e642338485091a3e4c7c68135008a0f148f08e55005e0ef42248dbf01924a8c2ce425d84ba3caa064cf93078a011477c81350a8e24942358ef91f2624947b68e55026a025c064821120624efc3d392691da111ae7b68e55005e3e4c4f38f9b2966085491c4449890a3e4c2468f8d1df20e64224855724c23e5c706816908d511267c983c51df204d42338838877b0ef48af8ed0877b43648f08c0e8733030c05e90b11b7d0a761e7826103b3491c7c840c99c1a3be47b680970302186c1de8ed101f24d447c9802d000a084477c813301924114593807d00ea3e341e281d922a2151c2248924825704ac2388f8b1f360f1c0168041053a3d5c25683990b7a203c40588171f9616bc2eb8f430a5e0182256c0411f363e2c238812b053a3d5c24f83c7005a14dc40b8835095a52cc2ef878301860ddc77c4537853a3d5c1e3802d1f9616bc2e785d31e8648e4297c27b0176383214ec3c7005a0314109878b0f0648e43e488170732173c7e541d78366019a04fcf6d0f8a36fc01680df1abe025c0628211053a43947cd83c1078a3e2c7c985750292027c39582231e863cac12881d72492163c167905f1666407457887110dad14b60f585768a570a1c7a1425d9eda357c1038211042a3d0c7ab825d1f35148602291811f19143e9d48e0c870f3e5c1a6c1631da109861e283cb1f1a0e1c7c540f381e609841bb8f6c81e703c4079827b04f239f2130c317003e009c1a6930704c236fc2878f910812279c2b98f968a1f100c6df41d9808a0f140ec402b843e00aa26fc3e30aea125a00ac2130192005226bc70f0e2e131a1c6d4110985072e1c385b724f24e0c2dd81cb071a190226ac22700c9134634081ea89570f8c93744a384ee110220cc71101620cb420c873a88b30a7ca5342dd8cd61dfa083c8a7116a174486b40098082083416e8611020e1f1c3d3800919a1110e6d78da7030e36c221bc52308b109660bb905d071d092633684d0848f151c33583f105ce110c10441fb8ec6092201cc92f0bb219142bf866b29c2265c0fd9221116a0f2c09b89fd109e307425585950d0a00e40dc883b086e091c46793448493) (ReplayFast.packedGroup 6 0x283c574835114f501861d7849880230ddc008806700c201140b68a4a80cf52bc0fd40618022410c03390c7004e00241bb837514e62b7c0ea836500c101960328dcb1e7209544f740678456004614f801100ce472c013800903760ddc0478009037629dc53e851d05520d2c8758b01029a29d427b8788811f0d5c506834b21d6057c0b18a0b09ee0192033c009160901867b782d91e5d00460088027001206ec1bb8375052e018416782a9053e2c040d9804b077e019c7b78ea5008204a456f808f125a2c645968a0f0cd6394432588b5109e1a240dc843b0f19023e1aa8a0880cf2b7c1b28fb7165901860088027001206ec06e8375061206cc030816d02be0a7c4fd80671cfa3eb476a88d301ee08bc0a88ad280c30024013830906ee0dd414f80671ede396416d804f84ca29ba008c01106ee2c7a008c29f068a009c030804f00120ddc1ba87e70022019e1b2907f140a0d5c5374011a0ba3b547b78e59002203a416d92b1260e081c7a240659cd20b6c7bf404f86ea013a030c377001201840229043037608ac863806502c6140c55c854100cd004672c8f6f1e5e004476a40679dc639b47c080111e75019606e822b068a46a45ce817a80c304ec078816d1496043a022cdb30089002600491e102be0ddc1ba806104f639f2030d0010b250116821954b037d002604a837706ea02840228c3b009e009c7b78de71d4a164c139827b013e131470a8f2f02c23704a0d80bb0011013e1a28064808b019c0d9804b054a028404a80dd06ee0dd40138f6f025e0b6c0308045154a2c7c752804f207e0bec3d485ed0ff23ec410a8326808b3dbc6b085fd0dda011407e83df1ae6013c2dc85a880c302841bb83751ede009c152829f00ce023c04a81bb035639e40df80611e5e031c4fd89a50a3a4f743f988b70f461edc638903f034d023e1bb83752086015403040678366012c15280a106ee0dd4033808f07be0abc05c40678366028406e837500ce135405ccfa71f3a100c6e0816f08023eb2030ce79037e018455240a1804602841bb80bf163e02e205fc29f014202541bb80bf05be3c8c04f93c91e82009418591a91d21031e14f837720961f9c8c782d10d8a1b341518738817f0ddc05f80b99d220c2c7a0827b033e3822050c09506ee0dd4182829f00460b6c05f80a1187642bc1a591b1279205845898e8b04aa36ba050c377012a008c16d80bf05520c140dd80a1221a412c7cf86cd05f22a941b08a8515122a0402889b281430ddc04a802305b602fc14f82a5060a06ec47280b905f20bd40df81c906c2028436682a506ee0dd420e827d03fe17ac0d9917f180e3ac2050c29f0046025416d80b9054a0ddc0df82f505f2072405f830506ea10740ff81b300960ec42f680a0817f0d1460f8b1f0696443405cc36706c22a3204ac09501720ddc1818e4e812b391c1ba8e59012a0d1471b819904f6375205cc3751cb1027e14f9306812b0dd472c8e3506ee3d22027c04f1d49023e7b78fa90e3e3ec2032c349059646a2030ca551aa5013e1838f44808b17f439f402380460114013c023004e3a640278e0d0176064c05f8dbe809f4e6c0138e991da2065c7cc92610046013c6af8dbf02f6031c06285671f22128c7ab402380ca018404790a7124a008c70680271d32064c1a6408f8046009c30d808f1f1a0f5c03085471381023e01180610a8e01947c980271d32013c72a80e7024a01041e28791011e037c04a8f8b00ca3e4c0138e9908e20f140278e5501ce049441b80ed0bbe53a47cd409587ba0322011c0610a8e01947c98023077e0f3c9d48f908047018403280951f1a027c7c8892500ca3e4c0138e9908e24dd493080231b7e0ef405c839a8193080409a8147003502e60138e99009e39540738125005e01041f08f9b09223d5c1bb827f04f604d42f78f86813f01947c980271d32151c93093a91b7e0f741f2812a812b01842a392611b7e218c7c8937f0779018603080651f26009c74c804f1caa039c0928d5f19f204141e783cb07a60f1413087a11f223e2c7cd8f8d24f21eb42db85ff03963d0c18583071f0e3db414283ff0c3501860328f93004e3a640278e5501ce0494020846708e23e3408287a700c24d1404f4061804e3a640278e5501ce049408287ab105601947c984711f1a119c6af805f09621c640308ef9012a3db4a598211040e0f6c7ab8f4320ca1394139868e812b080404a8f9b042611aa04ac147004e3a641ff83db1f220ed404a8e0d1b7e064c202838680c306ac0138e990c3606240308f8680cb00ac0328ef90732151c0138e99009e3954092802f0082186c0c48f8704fe025c0648d0b00ca3be40138e9902fe3b4405c8f9103163e641e183c91f1a07a47c540c9840a14aa032c1bb005703247c880271d32013c72a80e7024a010406580651da2064c0ca8e0d1f0e0dd41b98287012e3db47a18a57019a0c1c3c8810502120efc01587a680cb032c0b08dbf02c63e5c0648064819703247c880270c36009c74c804f1caa3be406580e7024a010408287a70f4606243ee87bd1f0e06c413f8287012e3d0c102890508720a6a015c2cf004e3a640278e55024a00bc0208f6d20be00ac04b80cd042243949c783d11f16180c7cd40c987c6035c768802701923a6206bd33d01734efc047404f809e035c02780b91f22037c0138e99029a))))) (q (q (q (ReplayFast.packedGroup 6 0x145c2888bfc811f1b3439682f880ab535c0e986510dd208b41a882bd10021ffc4fe87d50fc6401c45692190e360b941e682111ce9004e15e947a800f004c00340398e920752009c50504561e741fd8055011e02a40ba8155099a151c07681fb0376551c01185790a1207a401c801282ab08ac0ba81550f3a03b40dd83fb0a0a15f42bc849f0a1207ec0549547039228ec5ac8ab31bf6305a0e4c99716b62ad40e48a4e82eb1414a84815503f608042b68a4b2a8e05d484984ed02fa007c1044175aa8e1414100856d02ee05e406d858502e908062828a4b045606ec2bb83f92126036c0bb814502e9055627f94d902a9026e13b809b27090556115805509fe292c0dd888d040214cc0aa820902fa244c84982048413513ca168444840b3aec0844201a026521c3b2406380c60eda0ffc385173214a45d841f58ace07d20fbc36502a231fa0fac56303d5077e116833d0d6a2b1a078c5330a024b9c0ec850125ce06ec29980f103bd06460c8826f1e2906460d181911d1107661a2934b0621019e033855b0aa6389a0eac2bf06c207520ebc95f0fd20c4a0eac44f199210dc227944c838f0fcc1d4851f136a4c120dad04d0be617a40da82fe81bb00343c140679c46154470f4013802628ea003c067000e02a43b380ed215203741dc81c7116620fc0ea800f14fe54642e5953483ab02a456f840729e2048a0e3c51d2446114206ec0ed0152019c85480070c9210d407680a90df2015428e90d7116a213c1ae85d9038e035c0ea8013968a03748e6400780ce02a407690a901524bec0768007001e2c0407680a9000e003c37c801321ae22d442792d30bb22bf40ead135048e048a009c0ed03aa02a2003c0a9016203b437c80070a0644d43af862d0c8607640eb85090a2a079c27482c508b6004c5a841d78df2435c5a281d71169076605492fb0ece0ee40764007a5f62d240548007015203b41f882e7048e08245a281d7909e12ea092c1250921075628c81cf9e222cba0e6c389164a160a054c1cd015208dc115904303a902a60e692fb17e2073411b80a904560fec0e6823701da040c21a8b4f148a2f8c3a5822d170e19241f68248815344d40918b4f045607341fd8103148a02a458341cd897e07640e681cf2086040c11582e707e208dc07681f50c9210d40eb8023244e144442390cd13fa207c4278851081a1044205855d0abe030c1e584a903ee17644c295530c9e233c84441f794760d4454f41f585ce0fc45a48aa3147e13f40f4cb4915460d4451f41d9839a073c081822b046e07645808b49015228fa0ecd2150c8602c40e781cd020608ac07684350046075c0ec85d9244e0544423884b109e261488186851412187411041d9a08607d42cc41d780aa073c0e68103046e0fda0e7c50508f107360f4812281db01540eb8bd5039a03b45f641cd8d0201545f681d717aa07340ec822b039d07d60548afc83af073411580550a0a075c52041cd80ce07320ecc06700aa07d459c81d903eb01540338b4b0a06410c11581f50afe356c97f8a3a83eb140c9d182bd07da0154a788bed0cda416431690130d8613bc0a686430456290497f8e6a83d3140c23c41d980aa08ac517850303af4bfc01141cf80aa2e0c02a8a41208608b4336874b00aa2f7c09185970c4903b6a788055039e2e0c11580551482015497d8aa506a208b415e83ed1c2203b409141cf83f6073602a8b4a813719e404d41cb9f7e13c20e4c351004506fe086801a836b0cac194801a8257057c095419da84e090a0ccc2c70369065e10982051ea1060e07d873e813708fc04d8289052105fe313907482f74984145414780ee0f5209dc23304da18ac1594135a0d6221a08fc11f02c20d2a098c571013904ae0b38238823f047c1b48026823f4bc41338a3d231d04760a1944e8217042c087c4f90245042e6348bf6821307ac2be40fb837a033421f843d003103de27982a9037a0e0c056c1bd006e0cc419780f7015a4e0406640f7866202b415a40f1a77e1192031ce9d0ae202742b1907117ee00dc2798571013a03c42808bbd093e494c3818123219e21144178475074611bc5f48063170903c60788571013a00dc2808a1c81e315c404e856320e200dc606850109cd03361db857c818b03340628dc681db43c4402920c81d3412444f90cd0a49037e2b7857303d503761b28b4481af0a3450a40cb86a6008a064c51d2079031e2308392817f036c14740bb86be009a05cc565094502a61b081cc81430dc4259409f842e16e204ac0790151023e22a9056804f009c1bd40658162060a027c5b31c1101160b98ed302f9009e004837c8023013c047400986ee0194058800910f20112004c011004e00240dd8b19162213d404a4011804e00441ba800929e62c12013c06523960a7c01380090376027c27d809581420ddc0328b1f1656472c00880dd06ea02547dd8f9f228e234c9e640a186ee0194008816d05f21b347cf409f95ca0d5450640959f5a3eec75a913d1dc1019614f8011004e00240dd837706ea0254050804f215e48fc08593c902be05840b1809f09ee0192027c755009e0d5c1a98a04814328341ab8a76813f29d41ab8a0a812b0a7c0088027001206ec1bb8375012a42bc91f91b302164f240af816102c62c6458884f500c9025614f8011004e00240dd8375011e1deca7991c0811f) (ReplayFast.packedGroup 6 0x8c01882d9041a0d6440387f50f861e3c19381db24920efc38c85dd0b1e183ca908f50810b008c77482d906b2201c3e192492a423bb2040c37100123bcc049808104fe38240c08ecd26c20dc47bd80091de602146dd802304fe02447048169017a3dfc2ab81651c9e2d8c16f8aab1e4502161b88d4d00123bcc1b680850a8e024c040897103e23dec2ab8f7f017238240c095111d9902067798f81031e0202042c37100120214049c27f0de502161b880091de6030c04281b10f761e7c13f82a91c1202d40c0818f1d9a3e0407c9045164e1614239408585e247846ce408184fe3822030c63f0c6e18bc049404d86de37fa00ec0850e220d2c0ab90af004e054c026832f01ca0064030801c80f73bcc7878b611e2d00ce0e0803304ce0dea019cdc91f563d8c7be8eb31cce2bbc7ca402b8992412c001c4c9013e06ec03f800302de01ec04086cb20aa1072001c1bb0056002404b84c90e32027c07a807f09be125c1df83e707be39740018f791f063b346dd82130d0600ca001c097018a084408082db025e0c9c3f987f70f4643940018d828203025c71b8d47006636b2068c23f142e0d4c4fb409f82c606ec0b084df161502565a3824706a208da03fc1bb26ce01fc07a800907aa0dcc04a910924561b3438692891cee427c1ef8de31822065a04ac07f09360cb401581490012025c03f80f507aa0dcc18b809505163a14068832f003606741ef8e5d02f604944e2839906ce004204ac07f183e1cb439981490012025c07a83d50d460dcc18b821b026a06dc00d8d73012a027c72683df1c8204047d28124826b086c857834b273604d2092c4171f4e3ec472c8041024904064e58c030346066476f8101156218ea0cbc17b05f9020e8ae91e1128901fe0db80830292039403f832f099503961ce8e8081070f540a480090d460dcc194809701ca034400d8d7307be4b9420381971d0a05ec4e29259016e09440418a3f0fb2373a0bdce851ba205ec13691f900424dd2203c3df1c9a304482689b902da200a072c329029200241ea8373051606dc6b992e501ca30421eac229036e101a1c6c3d5020503ee39a80fa846302c415490150ee605241c682308323064424e4375a7aa048a1b7ce290ab6389215cc6f505350ac61cc800f002108cea9b80e10b050876629911283ab257c45883530d6643dc80541b587e25142076c20701d904f61ab8351058d023632e82b1046619e404689c5173e04f40da94b68137147480c409986da01e604c913722121d3c1548079091608742b6809b270a446474280212615066615c819518050266915836f226e056429a867f27e244243bc8199013201440aa812303aa2d2c5a385d50d2107560a88ed506c22bfc5818aed09a62bda04cc3750dee2c0410a91c5178e2d240ea8bb880f319fc884807900fe02646f1421d8cfe4fc488486a1205a1a8c10e8e8483331de40dd81988877113ca25441ba2be0d3c8ae4199892606621b7c6cd06dd105e7b792f51d4905ae37386e5150d050615481bb21aa10541c14035837600d2072c0f5004e039425c801881cb407407240f5837605ac24d80f50e9e1c34013832d0e66106a07ac49b02da05ac0a08027065a1cb439980f50ea22ac41dd8416884f0ef4081441d877614fc20b440b89ee2c820b5c40b02da05ac578904b1889102e0af816d06e610742a1840a883b057c0b5837300120eec29f809700463e047718dcd04a6021c2a6441786fa3f7a205c4eb09362e5424b40db81b60f8c00c405f80be0b6c6ec84a716c5101e1f3814b0035100e3a886d4846b0084012823483ff138c1384007800e07fa1ffc0071851042e003810a85bb001c16e4045800e0112008c00700210cde0038336845f001c11743fb800e31a21fbc00720fd0f8600387ea87bb001c58b43db800e2b621eac00718dd0f0e0038a288783001c66543bd800e42521dcc007185d0ed600389fa8763001c7bb43af800e3b4a1d5c0071cb50e6e0038a2c8733001c3f34393800e54f21c3c0072aad0e1600393f686fb001c223437b800e1cba1bac00711890d3600387408693001c895433d800e287218ec00713c10c2e00389e28613001c4984307800e267a182c00716450c0e0038ae885ff001c58842fb800e2c3217cc00716750bbe0038b8e85cf001c54a42d1800e29a2165c007175d0b1e0038b70858b001c60942b5800e2d52159c00715150abe0038c208547001c5af429d800e2ffa14dc00717ed0a460038b18851b001c6194289800e2bca143c00718090a160038c4284fb001c594427b800e2e8213bc00714d909ce0038b9884df001c6114265800e29ea130c00715b5097e0038aac84bb001c55b4249800e2802123c007159d090e0038a52847f001c5234239800e28c211bc00714c108ae0038ba48447001c5b44221800e30d210cc0071609085e0038be0842b001c5f7420b800e2ef2104c007154d08160038a428403001c5a641fb800e2e120f4c0071335072659e851316ad015e02b8aa9039207a4a09810283d3015c55481c90e2a47cc0038aa7154a015c55481c90e2a082c29c8a9b151e438426e8aa28393001c5538aa500ae2aa454c81c90206109c54741c9800e082c553874514e629fc37f81d50fbe048a02bcaa500ae29ca0bac11d02f905569df939b0af904a6003850681db01040948c2c8153)) (q (ReplayFast.packedGroup 6 0x852029c12316021a7c078821502062fc49ee88b10f0a00145a487430af62a8c029807b88be444a029c32d0e221bb4013873b1e0600040294061837600c202fc36503a9017618b803180620e0a02cc11103261264226884280a712e417b404b9c0600044f4404786c2045c4c78c4f015e07bc0d4846d238500f6198822500020024153914d0096011c01e86c50d9a0f9439b404f80f214f2026c3ad07fd010e081928d071a0d5460340318002009a017c26107b60aca016c70305f5007e2bc909307f1003606180b8801712d40f5400580de056c35d8240800309fc01880050002002c13c808100460dc4004829f23c2007c107800d1a0634b46548d95017a081c026401f827e421458e8042801b000410f8371053e002c8f08ddd0b1e0aa401882790102002400f8e3d1c8e39940c0818f040e38dc736904520221234247807d08ce397c2e483c52036183473785af0e3e003443785e4803f002400591e10102083c01882a9053e0a0413a801f0002087c1b88ddd06d2001413c802f005a3c3c7a68181031e081c76e8fdb208a4044246848f00fa119c7e085c9203618347ee83c701b900b601182db005e4784107800516c200b402682071a760b547a89011091e166c2cf86da809b0b6c02f8ca2805b00bc1078eed00f6081c2d0802d1e09007e8f080bd01821f5c786903b003e34e408d80df1ca500c6000800b04f2087c040802306e200246ff8c89053e3814099820706d247846ee8dd505b6013471480310fae0244612404d827e03f458e86ed00ad010e01293c8806300bc0028b611c62168470c802d8796328a005c29f006200240408df100460dc415382a906d209e413f87d7008601340278cfd1a02002c6d88eed1bfe2c040088a09005a081c16781a1049a0c8c07687f10f3e046405a83a51201013e3eb8df1030e369c0278e05005a004410382cf06461afc07687f10a8e1e5408c905b03f20e9c70e404d8fae00146f88e891b5e3a34016820708ca013422585470ad206c475887bf191e120c754404d805a342c2a3844080870024018827f0fae001413c82a7010237c4000821f06e2010c7448de51b5e3a34757802d040e0134685842b0fc101361df83cf07a20f2400d8eb117263a9c0a285a10bf5010e004803104fe1f5c002827906d20aa415380811be2000410f802306e2010c0058db11dda37fc7868b01002200b46de8207059e40fc3c68e3d077e06fa021c005030e369c0278e051c4a00b45808011040e0b3c3c684390d7d00c606c800904fe1f446fc40018102008c1b8800900863ba416c820d010a38f400080931d12039c958800b84f23ae2000c00900860dc41b68081053e013402c805d000236c406c805300463ba416c80311a063c3c03d83cf078a3c34783935900c2002c2414093809a0efc09f804a810b0214004804306e20db4040829f009a016402e80011b62059413f8df8810b0024021837106da020414f804d00b201740008db101b2014c1df80231dd20b64018936d0272006c1138f1700f60f1c2438f0680033ba4106802305b2095400087f306460c9c042800f14890136004804306e2013417a95210126478475c4093809a010c004802306e20bd477495211dda020410682d901260c8c8f08df08127070c95287f0809b0204011800900863ba416c829f06da0dc41af8297009a092450189ef010a1c1419a82b101720aa44ff86471d82172c39f837100120a9c1528279073a46dc75c404d810200240218ee900460b6414f836d06e2095c125804d04fe37fc1b4826104ca1c141af829705520acc19b827907b619ac7608eb9110a172c0cd873f12e23c52026c04d00460d5400480431dd2095c14f836d04fe37fc0608369052e0e6400882a9143e19ac794858a809b008c1aa800900863ba412a8db104ae020416c820d00620a7c1b6837106be0a5c1b48399002223ac382804d0552287c13c8ec11d72172c8f08b3700f501360b481711d8a0a5471e4043853e010c04f80a7009a0da413f808106da0dc41af8009052e0aa415282790125013613c804c814f03941b882f5013e010c0408023001209fc053804b23c205941df80c481cb0dc4a6140c5800a083401881330f1600042214093800a083401182d9006204cc1cc80110e0a024c51a878f0542147440382b106b20acc544825720f215640354093800a053404982d51ed625c407c8f4d164e0f147a34093804600441cc870505b204cc18080c503624f7428e88b1201a024c169834113fe185c072409380460b640498a8904ae039621c806a818b0e6410682d90f7a1efc3e087f526920c9c95e82b1143e0cda026c09f0102008c021829f06da0d7c00482a906d209fc00280a71a7637e48f0817302ee13cc06283bf009604fc0f583b52522013412d40c58732083416c8031026628d43c782a10da2147440382b104ae41e41ad40a784fe0dc4004858705e901360c0804c813f09fc00487d7053e309405e8091855240ec00f80911bf237cc8f0811b030a05dc49c8e2e80031f0452e82d904aa000405340438102008c1b882791e32010c154827f013e38040c380e51d1601f409c813f1c8a031479b802f05b603e4808818f16c23cec79e848f164e172480d8fe4818b031470040e5830e3a2c82280c583023b1a061c13d154902e61d58aa4813f02f413f8e008127) (ReplayFast.packedGroup 6 0xe604c803905220b84825827c80730fc410083610e16045c03c80390122181421b412786fa04a47e8405d80ba487208dc0e702d2046c0c99170817319fc1b6829f01724842002c063000904969c480e91f4d01661f9842111d20e8c02c40ad826600160568030800706a43b98005025e000c8b5411f835603a42b0401f803e15da08acb31039103d6014823481d310d409f40c1a1ce2d1c1b2843324762ea205ec9230045027e081843501c900f61b48027869600f4013915f228e028201ec03d003a0d2c6fa837f02c2370404b802304a6056c0b1837b1f5900f613180bd004e00f404f40bd869605640ec81bb032100ce25e87330e5a0d1c1fc401d847a0d7c00e841b004d007601980bd06be00740048031013e027401e409f801200c404f82a5239608f474083b703aa35140be409f86960a9c8e58167072200f46f7401d80660a9400491cb06be46c4013918f069642bc366815b02ae007474080c101d100761a5815b00120a9c8d8801d228e05da019c35f04c603d41af809f06fe42bc1a5823d022a047c8e581b7033a4c1c1a5816102c6057c11e81d70e32056c8d8832f157200ca04fc35f013e06dc0ce81250436009a092d0af069608f408ad39b18d5027e857834b239608f404f40f586be46c413190eb0a8102f61af80bd06fe0d7c1a5823d228e072c05e8030813f0de472b809e81d314fc0c8409f813e0de205ed0eb06be00248e591b103760d2c0db8161033a04ec98380bd01d215040e040e9869a06d205eca0906ce09da05bc683012d027e04f8c6a80fb00940d085090a6a14cc03e85cb170e2efc2fc842d07da1c1c440887f10fa2fac893882105da02bc58380b5053601bc5a787292386116452240b5a83243ac5a7407d8b960094299850900fa488c8178af680fb19240dd88b5109e01f41ae40a991ae48cc7c24025837603c4010c501004a080c01080b701aa15e2012c46504060094a12919480fb10a408440798a46054422786fd057e00e408b8361022a1fa44168476808f011c886807d024602a403c81fb07e60d7c10586fd086e2114893882f04320afc90e80390e3a31da054c0a9024501f60918047013201f408140a9808e040c03e80a902060df4218866d07e614440a886af108e212c86688272206214405a855f015e06344c7820523a21adc0f940a9820607ec03ec51102a213dc03e8fe2808f443404c8bd5024602a405e8bbb01d205440238b0281d346c415540bd812246c409180f5144202f404c8bd4817b054427b80bd01d103d65dd81230122191c8d8867f01ea02645ea84f706da14f459c929b07d503d65dd852308160d541168bd500f20d7c21d8b82817b0d54520409382a2077a048c2af012203d41424091859619a42c091b1058e0abc0a8864907e2149c21680910cfe2eec4ef8bd51c22024c05e8847052e209ca71836d016a0fa416840f587e246c416387130cf60b2c29385c1108e489c21b8bd513be2eea076c0f501da006a08cc1a90185039607281bb01ca14d40d4812502320c4409e84c7029600c2072c36d2096040c0a981270a7240440d484e101ca0dfc9cd8fbb07821a52093c36d004e054c29c92f50336049c6fc419b835207b41b9819b05064dd20f6c153035214e49bb837e83370ddc0cd415386da054a072c0e5292e3afa0f5c6df0d19076e27d810282ef0eec29f817708c5075e1a2834f2351075613180270397106c05041c780023b7a0bbc9811bf903e68f0817701f252fa0e1d1e1119906fe5df80f1020505fe9098267299e05fa0decd47018506d6146851104dd03a628880e9176d065e25a81a2800b065c00291ea836311ec29f40058462001207dc0fb000906a61548004806b00d4002408d811a00120a0c1410009068e340852c80c7018c00241a18d0207d20cdc4b7000903de07b8004815b02b400241098d0204220ccc1cb0009060e0c18004832f10640024193856e00120c7c41f000906162fb8004806f00dc002417b8702001203dc07b000905c620a800482d352240024153a0f600120a4ce430009051e9718004828b5474002413f8d020ee209ed015000904e63408f70826b1a04a3c4133837a0012097c2cd0009049678d800482372e7c002411987de0012088c2ad0009040630c800481ff507400240fd93a6001207ac5f5000903b62f9800481cf19e400240e58cee001206fc65d0009037632c800481b310fc00240c78d420012062c69d0009030e35180048183150424a40bd87e60e246b384da8173498409d40b58862146c21140a7866a0ac204fc225028d024e27a81b4812319c40e3400b806e002a031c1bd00c502161fa80c681031d441be407b855203fa032c5090621014e2708064800b008c0298099042a01ec1aa8353000a05440818aa3147e144484094f517b901ee03d80531692001410a949506962a8c0a68357147e07b4330908117b901f644f90cd2071014e0298bf080f7014c0028527175a46c45a440539602001429491fd0429001603d812300a600143ef874280a701ec10a8053214a126c5dc8bed1602045c0028b4906c2075c551826b1d6101ee03d8005800a048a03dd04b160201f408b870b00f63e945808b4917e22e0415f89691166449c187831700c101f60298bb880f72c047d2821516922fc40818f2127ba2a8c45887850e5228fca7a810300f6))) (q (q (ReplayFast.packedGroup 6 0x1969118a0906aa01e2008c1030a3a004432984fb004602c408d81a9012e039c028803d0b9601b4a7480651eaa04041af80c120f222d440f8b832056094c520406d820613ec01181a9012e1474063862b01ba01b43398c630856421c9128fd301360ebc0d58b090daa00c2036c39b0d8e093c11d40658236194c081851d002213ec01181a9012e01441f294e922e201dc0db80d51eaa182c0a2835f03fa31ec83c919b010636d446b8df908ca13845284011809e0144552811b0352040c28e803d0022040489780c0802300a40278051154a1be4384803d0206194c0328011014e27c2008c04f007a040c028870900222a92032c51d27d6313453840118ca6147427d8c6300224fac53840518052040c28e803d009e01440c280030236019427d80112a26227c7f6806d244629ba008c6530a3a0d54008816b2489019608189f314761b9414940518206147401e86470cd6014403281db020e207c427807f29ea4b4c077821301020a4c81586a901123b3a040cb7d0dca01c4576407f944e1474083884f0c8e00f42188b9b071219ac28e8a15119e232c1b2809b0bb606b40d7831e80cb040c27d810300ca0b2445b8787116a213c413881f009e014432389f50cd6040c28e829f1c7651a496980ef009a157c2ae821311da06b40d783d322a90196027803d14fd014602881030cd600fc323851d007a2cbc0ed8107103e213c1c482531dc90146081866b007e147401e8051168e1c0427d84c080a319ac01f851d007a19f43878051116a22cc45888b7104e213c89387850f0e0ecc59786dd0d4e1ab42188b9b0b963bd48c181ef0746109456f836718ba0c5418b81871fe21cf2028c66b007e147401e922315bd013e081804f00a2019203ccadd20462b9a028cec9113e3fb44548787114e209c1ab8655007a0142032c029007a013c3738065167a228c57a40658052040c0278ec90a36227c819803d06ae1d6ca6d8b4e80a313ec373851d0af64fac8ce8adc809f00a40818049007a013c28d86e7059e13ec3298293073228943ae88a7104e014442f861d1422321a028c51b00a206343ad405189f61b9c329875d113e40cc28d915303021d6a027c029142615ec51940498ca6040c27d86e7059e0a7c08d9501114e207c4138049009b40ac28d82ed014602bc0bf40498dce040c889889f1fda01242bd93dd007a2b72024c02902061b9c5198af5007a2cf41a981330235011e0518ee4808b00a42a1401b865a078c2df81e105ea17f4086801b00924972021c4fb22ce44b2014d10d0052039404c83248053008c014913880730284a1c402b822e0862014c02906da4434027402986da00a429c836b025a1f7c04f91b1005600e402193891f46011c03c403983561f7c29c836b0206027c28491b10072076c2af88530f0a53d40f59112805700a43ef8539020609ac096809f00564e240228f1302ce2e8a015d26127120712014c0b92362412c00691b100724434028802b00520ed43ef81bb00ca442c1174029805222a43c391b1007213ec21a85172a8900ae068835706aa2a02014d1b1225a00e2000c0010051009e01580268067114c9b182fa805300ac0184027802a00c200cc38503d6085a00ac00102964e0400a8001270204640008019029601fc1f184ab098615a407b8f8e803300040a5807f0032009c1f184ab098615a407b935d0c41009e000938102310066000814b270200569e1811880034e0400a814b0956000424d807f0ac6140402891b7009a071c0c8400182960054255805100fe4e04396873300321d4c393802700023b9c6018e8303160d0c0ad8edf0ac606c200cc14b002a12ac03f938100521404098856300320244019800101a60692019c33d1dbd00a6014829f0e5a1ccc00a81290ea21c9c0a584ab00fe4e0404080331dbd020603f814b002a12ac396873302521d4439393811f8900a6399872d02960054255807f270204a43a8872700523b9c60180e300670ebc7414029802a19240a5832f206a35cc255805127020a5c0008fd7065a008c4918011073210d47d382c306c6045200ac14b002a131c1ef93c300fe4e04401802904d649845c98d63014202da014c14b0ffa005603f832d002a036c1fc401580660cb419787330e5a00549c08ddb0206006425e80811bda523ca028029017a18ac6c493c1080a07940558dce817b464c01e8dea81034e0403f8ee7081210046e780cf1c4a36243938187180500ce1968015029601fc019829f01790056028807f2702151c21a849b206a2fec09a872d0e660cb41df85a50a96142400a82971fa201ae21a8649077a01ac3828218802b01fc2a584350a8e3b9c6ed8cc31faa0df404084030dae300c00a81bc803312f400c40bd807a02f209dc6ed239d04ce889889f2066229c427881f086a13ec32383610c3e0ce48dd861d0c4603bc10e8411042623c2044c3ed0cda191c3a291d101121f62097c29f02fd04861e39154812300e414d40678a1200941ff403981324e2482580990072443403340799d56404460f81211dae3c240c08e1e80cf027c028838d1f99011e0c48195033e3c2476b939b1c3d00e604c910d00a200e4162829d07c20bfc1c382c5086a4e2429e8ead2022307c0908ed91e16060403340398132443401c80470a3e142c13d4047850e14341774039a21a00e415a904b008d) (ReplayFast.packedGroup 6 0x12c007833506ca001c07880250a12002c00c82bd25b2003445a88b31162207c4139127201a53740168317006608fc17782fb05da0c3c05780291dca028c09740338012040c0dd800701e2009c084802d06620c5c0078019004a14241b2800b25b222c480694dd1166449c45a8827057a012c90e8a0905120bb419f80af07460ea4182812f017e3f5a016c061020500660058103000e03c400783650012012c0dd82e704be2aec459912700620c5c1a4921d04c9002e00481030376001c0788027021210a40128509001e0d94025805f25b222d4459884f224e18e42e5873f062e01a454c82bf2439001e081800f06ca0cd4004804b037600643358007007e002c02f92d913f222cc4588031224e1e1477e8a75062e1c1418780290c11002e0048103037614240cb924a800f00643358007001640f417f400b8032040c0dd8009005a09cc005800f0096097415e8365066a22d445988b1103e449c80694dd048600c407c82ff062e1c1418780291dca0e3c0518174805b00b4081400f801e016c01380590012012c03e873f062e00cc2c5921f15c100ce459912715be2cfc7e78e7b2439003e02d80330376002404e800e80b700cc02c8009009600640788a830dce2b8c087807080b300640ae8122806700f4019404782ba00b60dd802c8067002402581bb003219ac15982a301e2019c15a83f7060600cc15d88b3224e017201dc2e729ba08e200cc019095e07ea00cc03d003212bc100401984d213340dd8019005b009c05381a2803306ec0188009037600f425783f70032002c025852904b2053408e84d902fa20740234019807a002402581bb07e612bc294866b040208241b282bd00320814018802904320c5c81e8705225100661a88092801f06ec01380a70aed0036382802c801300f40048b4b00120034042805b00320d9403588b10f0a257c01d95008013016c00c800d010a00f433580090df2003c1b289dd00d622c43c295010002015a007c03d001e540400083750052009453f850929c222cc8938adf1cf60c4a007c03d113e3fb4043400d80b6002400c803d001a003c043808511621e141ba80090032016c01e8085001a003c56f8061004a14240788647010e22d4427836700de22cc41f9127104e1be43358317133a169ca3385e1127a073c59f8059085e129416040878b1653842848529004a2b8a007c00d00b619ac00c803f001d0036042803d00b619ac00c8a41007e021c0069257113e3fb42c58ae6810f016c00c866b148200fc9674085807a016c33580190dbe07ac38485b529ea00fc520406f8cd606e42f1899c80d7016c004913b25b222f42848529004a2e5a02dc03d00ee03440958019020e228c37f80790032016c0008fe3114a20fc19a81070c8e00240dd829f29ea01fc2ec92ed12220e7c391849f0db2074418b84d127fe50fc07c812319360544a3e405b807a015c01e8019019601da00cc019008b00f4048403b80022a92007c00f1411006601e83fa8013040c9c48435024e00642d2806f012214747e980450082016c7bc80bb0012025c10884670206147408684350c92394401d88b5116e209c3c3811f026e0f4c38f831d06160b2c217923880b74e2408184350032049c03785a5012214747e9804106e60fdc7d34041808a36240818f13090a358c018926102fa11744014019820610d49c48041003200e658491e100710066786812709c23f4c00c8612807300e47864041801205bc0b1816d012e371c76d8e630046021c4a983fd0f32016c3d2926880733b6c0b9818124c23892015c42d07da14c4324881f104e213c20884230d1202cc1ae40298056040c1e1813106ca14740ed81e90082091410c811b022642fc21a8649005204340fd88b50076209c109842f02420cfa015c0390002151c07880250a120164035802b041501ae0348117025a017c54c406981a2017c5394059967e045c56f40398002043c0918209014208040fb820b040202841b281230a520df4085821901ee12d43888705021a0e4c3b881fb10520162000c039009637d4000810a80730df4000c06b0002037c0a0400180d603c400084f303760424078800100fa16fc13581bb292600e493081391bf20f5c0b2808501ea01a201cc03102fa05e40aa803880d701ac081946d01ca0f0c27d83dc80d713cc035832d03ba079c022832d01620e5c22d82eb053e4ffa035c00309e601ac07a81e70a12040ca36832d203e51d42e580e50c9210d473d803a80d703d40f3808f03fe034c0228069090212e4042801b074100a6014806a811700a404540678052019a001c029000502d601480b4826300a4213412d805206fa017c029005d04ae0148bf4806b00a401a412980520ae208cc0290255001e0148006822b00a4575410b8052042a086c02905b9041e014862881cb00a41de40e380522ae206ec02905ad036e014839881ab00a4a0c40d38052405a068c029160d033e01489a6818f00a453e40c580522d5a05ec029155d02e60148b3c816f00a45b940a780521512050c0290535027e0148a96813700a454640998052280a044c02914d5020e0148a32810300a4554407f80522f8a03cc029148901de0148b4e80db00a45c3406580522efa00cc103228a4efc23e401181ce06a402881030a3a00f408d802309f6004406280dd00ca22c43c280192221)) (q (ReplayFast.packedGroup 5 0x40c05080c90cce052428e83f70cde25a438287e3102a0aec38c874706360c64009822b0dd2074c0398aa1200e0b941e680eb0bce2044082401386a20be2003c00b007a040c050851d07ee001c007c8b1201a4b44100400b840a0026000811a800f028491d90a10595000e000804b0005000600080070089000601e8001000e002406d80228013001c004804b026200240258103007a0004003807900ee102c09180b50002001c03c80d1002e01da000c0130206000432380070012003c058832d002a002c03686e50cda146c86980e1043900560038064801f004c00782450091003e00380130206003c323829f01161d5c453881f104e013404f4013801e000400380090376012c04e8031002602f4023801525ea03141c7835302aa382a009c009037600c4198804b096a042412c811d22be05f40558139051e0f5c32f86d2801f13ec0008007025a043a000c00708ce003c00084fb020613e40dd80470246020403b80d100620374045802900420d4c3858317002a142497a80d500da4874749866d07da10b43f687e9104e004c2348420801f119c00c801b001e191c004804b02061d5c4548787114a449c453881f059e001c38c8435081a145c2ae855f019e01dc06884a1035e0afc06a91c307b2487200dc00900964e7c43580270231006600784670012006408181bb013a00c4013833104b205540544019807a001c040807701a20d4c099400f8dca001c045800b800e002400d807e800f002c003854700a20022005c007001e394445a884f014a0064013800b0e7e002200cc03d003200243888007001e394445a884f104e207c28e85470cd6192421a80ef003a4e2401284f306fa081422d8413045a07ec104838b0ed60fb417982711afe094c20783a309de0e5402940258012002c003800f1ca222d442792d30b9610d4458900d0a3a19ac2ed849f239e02c401d802b0826082200ec2450012002c003800f1ca222d442792d30b9619ac0778213086a192400c8467116e1edc3c388b30fc6209c40f851d0e3200742af8561000200a424f83d3060e07a410481fb034e473c09d82bd07da10bc0a788f10dba085c207833b106e164409b82e2803b0914003800f1ca222d442792d30cd603bc1098649104e207c28e81ad035e0a643ed81fb1d2a073417940198c92002400c86ed000e003c72888b70f0e22d4427800b05f20f0c1194019800e003c72888b5109e088c32280190762160c17c401980121c44003800f1ca222d428e867d0b820be2005c00b001f00741fb400b800e14742a3800b06e64e240748fd300820ebc01c400d80760be2005c0070a8e0492003c0090206) (q (ReplayFast.packedGroup 4 0x2c03a814b02860edc4898011800e0004046400b801e08a4167800b0665003e03080068017000400381bb01f600c2004c17502f1001e000800b001e001c0118355066a002408d80d6801f003c005803d1695003e0048011001e001c0818001035213ec3298f2520f1002600991cb00ee008c0048128802700f400080230236036a008c02302061474081851b000e0024041835506ae02e48e5809e801f00040d48007020606dc01e800f0a120454071851b0a3a116c05c819902c60584011902706aa39cc041400f8002001c008800f007a06ac005810300460d5405c80b70856010a007c00101ce00040db800f028e53a407f400f800200f40db81b30356002c0d480070206004c214800e80270004061817b01da28ec4c9800f113e10ac7f680c10105003e27d80430abe2884044885310a20d943c28fed22261a9c3b6400b8002001c08184fb00060614847811b007a013c00880c70136187c04c4007800e002c10491cb001b0fec050400b80060822003c03d0002001c38c8103014214740d4800b07ee0034184830329ba440c02a88b915fa19bc0808304801b028412282cf001e1ffc45989690019003e05083f7001e000489387e30576028438283f70206147412282cf019219bc333814900260c340f780fd012a1c6c11040138002) (ReplayFast.packedGroup 3 0x3c0008007000a000c004803d00ad000e0038001001a00d40058001000e003ca928171018603341f3832b0652472c00180b10af2039c0a0818f0c5601ec26b80f108f60ba4190400d8022472c001800c8023001c0008009007a0044031802e80230044004803d005d004600380010159003e0dd8006801700040d440098002001c0058009006e009c0c140098002001c00581a9018603640dd82cf00120c442b7800f1d020444489801f000e06ec0bc9259038500260038001001606a4061815901b206ec16780310022244c0a1800901e640ea004c00702b206ec01882cf0011002e00381bb001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31872 : (runProg 6 (evenMask 217) (s31872,get4 s31872 0) p31872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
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
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h42 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31872 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,Z5086,Z970,Z970⟩,⟨(R u38 Z1935 38),Z5795,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2709,(R (R Z6958 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z174 68),Z3828,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1164 87),Z5331,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2220,Z6086,Z2220,Z2220⟩,⟨Z2859,Z7194,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),Z4294,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1343,(R (R (R Z5469 u42 42) u91 91) u106 106),Z1343,Z1343⟩,⟨(R u78 Z2378 78),(R (R Z6347 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z3010 57),(R (R Z7460 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4565 u42 42) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5713 u42 42) u103 103) u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6662,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3321,(R (R Z7731 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z5112,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1998,Z5835,Z1998,Z1998⟩,⟨(R u53 Z2732 53),Z7023,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3874,Z225,Z225⟩,⟨(R u87 Z1211 87),(R (R Z5377 u42 42) u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2247,Z6154,Z2247,Z2247⟩,⟨(R Z2909 u128 128),Z7262,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4344 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1404,(R Z5500 u91 91),Z1404,Z1404⟩,⟨Z2413,Z6422,Z2413,Z2413⟩,⟨(R Z3073 u64 64),Z7520,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4584 u42 42) u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5736 u103 103),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2602,(R (R Z6708 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3412,(R (R Z7781 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3733,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5154 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2077 u102 102) u103 103),Z5865,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u117 Z2752 117),Z7087,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4128,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1250 57),Z5403,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2289 u106 106),Z6222,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z2932 121),Z7303,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4384 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,(R (R Z5543 u42 42) u106 106),Z1473,Z1473⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z6494 u94 94),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3104 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z811,Z4683,Z811,Z811⟩,⟨(R u4 Z1822 4),(R (R Z5761 u42 42) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,(R (R Z6855 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3489,(R (R Z7826 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3783,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1114,Z5185,Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6014,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2786 117),Z7160,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4184,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,(R Z5422 u91 91),Z1310,Z1310⟩,⟨Z2325,Z6294,Z2325,Z2325⟩,⟨(R u57 Z2948 57),(R (R Z7394 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4528 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u15 Z1565 15),Z5565,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2479 u64 64),(R (R Z6600 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7681 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z903,Z4721,Z903,Z903⟩,⟨(R u68 Z1860 68),(R (R Z5777 u42 42) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2683,Z6913,Z2683,Z2683⟩,⟨Z3563,(R (R Z7851 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3603,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R (R (R Z5092 u42 42) u91 91) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u38 Z1942 38),Z5811,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2715,(R (R Z6991 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z181 1),Z3835,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1174 87),Z5336,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2225,(R (R Z6100 u64 64) u128 128),Z2225,Z2225⟩,⟨(R Z2883 u64 64),(R (R Z7201 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4308,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1352,(R Z5476 u91 91),Z1352,Z1352⟩,⟨Z2401,(R Z6362 u94 94),Z2401,Z2401⟩,⟨(R u57 Z3014 57),Z7474,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4569 u42 42) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u65 Z1692 65),(R Z5717 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6672 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,(R Z7746 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3686,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z5140 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,Z5841,Z2030,Z2030⟩,⟨(R u117 Z2738 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3878,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R Z5381 u42 42) u106 106),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2261,(R (R Z6168 u64 64) u128 128),Z2261,Z2261⟩,⟨(R u57 Z2916 57),(R (R Z7277 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4356 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1431 96),(R Z5506 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2417 15),Z6442,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3086,(R Z7528 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4588 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1782,(R Z5744 u103 103),Z1782,Z1782⟩,⟨Z2610,(R Z6738 u94 94),Z2610,Z2610⟩,⟨Z3418,(R (R Z7790 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,Z5165,Z1079,Z1079⟩,⟨(R Z2081 u103 103),Z5871,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z7117 u64 64) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4148 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),Z5407,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2293,(R (R Z6232 u64 64) u128 128),Z2293,Z2293⟩,⟨(R u121 Z2936 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4402,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1496 u94 94),(R (R Z5547 u42 42) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2455,Z6526,Z2455,Z2455⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7620,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4688,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1831 4),(R (R Z5765 u42 42) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2665,Z6878,Z2665,Z2665⟩,⟨Z3498,(R (R Z7832 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3789,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1124 u94 94),Z5190,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2191,Z6030,Z2191,Z2191⟩,⟨(R u53 Z2807 53),(R (R Z7169 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4258,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,(R Z5429 u91 91),Z1317,Z1317⟩,⟨Z2342,(R Z6310 u94 94),Z2342,Z2342⟩,⟨(R u57 Z2955 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4543 u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5575,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2485,(R (R Z6626 u64 64) u128 128),Z2485,Z2485⟩,⟨(R Z3232 u64 64),(R (R Z7687 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z914,Z4728,Z914,Z914⟩,⟨Z1865,(R (R Z5781 u42 42) u106 106),Z1865,Z1865⟩,⟨Z2693,Z6923,Z2693,Z2693⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z5101 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u38 Z1948 38),Z5819,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u53 Z2721 53),Z7005,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3858,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1179 87),(R Z5366 u103 103),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2235,Z6118,Z2235,Z2235⟩,⟨Z2895,(R (R Z7247 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z493,Z4312,Z493,Z493⟩,⟨Z1365,(R Z5486 u91 91),Z1365,Z1365⟩,⟨(R u15 Z2405 15),Z6382,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u121 Z3028 121),Z7483,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4576 u42 42) u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1703 65),(R Z5724 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z6682,Z2576,Z2576⟩,⟨Z3355,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3721,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5146 u103 103),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2038,Z5849,Z2038,Z2038⟩,⟨(R u117 Z2742 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3882,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u96 Z1223 96),Z5390,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2268 u42 42),Z6182,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2921 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4363 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1439 96),(R Z5533 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u15 Z2421 15),(R Z6456 u94 94),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3093,(R (R Z7551 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4620,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1799,(R Z5752 u103 103),Z1799,Z1799⟩,⟨Z2634,(R (R Z6792 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3428,(R (R Z7796 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3758,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1088,Z5169,Z1088,Z1088⟩,⟨(R u57 Z2097 57),Z5970,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2760 53),(R Z7128 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4152 u42 42) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1290,Z5411,Z1290,Z1290⟩,⟨Z2302,Z6250,Z2302,Z2302⟩,⟨(R u121 Z2940 121),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4412,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1505,Z5553,Z1505,Z1505⟩,⟨Z2461,(R Z6538 u94 94),Z2461,Z2461⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7632 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z864,Z4700,Z864,Z864⟩,⟨(R u4 Z1837 4),(R (R Z5769 u42 42) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2669,Z6884,Z2669,Z2669⟩,⟨Z3527,(R (R Z7839 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3799,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1128 u94 94),(R (R Z5316 u91 91) u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨(R u53 Z2818 53),Z7173,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4273 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,(R (R Z5460 u91 91) u103 103),Z1330,Z1330⟩,⟨Z2347,Z6326,Z2347,Z2347⟩,⟨(R u121 Z2977 121),Z7441,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4554 u42 42) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1637 96),Z5584,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2493,Z6638,Z2493,Z2493⟩,⟨Z3237,Z7712,Z3237,Z3237⟩⟩,⟨⟨Z926,Z5074,Z926,Z926⟩,⟨(R u53 (R u38 Z1879 38) 53),(R (R Z5785 u42 42) u106 106),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2697,Z6929,Z2697,Z2697⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),Z5107,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,Z5826,Z1984,Z1984⟩,⟨(R u53 Z2726 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3862,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5373 u42 42) u106 106),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2239,Z6134,Z2239,Z2239⟩,⟨Z2904,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z517,(R (R (R Z4330 u42 42) u91 91) u106 106),Z517,Z517⟩,⟨Z1396,(R Z5492 u91 91),Z1396,Z1396⟩,⟨Z2409,Z6402,Z2409,Z2409⟩,⟨Z3052,(R (R Z7500 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4580 u42 42) u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1736 u42 42),(R Z5730 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2598,Z6694,Z2598,Z2598⟩,⟨Z3375,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3727,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5150 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2047,Z5859,Z2047,Z2047⟩,⟨(R u117 Z2747 117),Z7077,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨Z1235,Z5396,Z1235,Z1235⟩,⟨Z2276,Z6206,Z2276,Z2276⟩,⟨(R u57 Z2928 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4378 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1469,(R Z5539 u103 103),Z1469,Z1469⟩,⟨Z2439,Z6478,Z2439,Z2439⟩,⟨(R Z3100 u128 128),(R (R Z7563 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z799 78),Z4672,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1815,(R (R Z5757 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2648,(R (R Z6828 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3467,(R (R Z7814 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3775,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,Z5176,Z1098,Z1098⟩,⟨(R Z2105 u42 42),(R Z5990 u94 94),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u117 Z2780 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4172,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,Z5415,Z1299,Z1299⟩,⟨Z2318,Z6278,Z2318,Z2318⟩,⟨(R u121 Z2944 121),Z7385,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5560,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2469,(R Z6562 u94 94),Z2469,Z2469⟩,⟨(R Z3180 u64 64),(R (R Z7659 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z888,Z4708,Z888,Z888⟩,⟨(R u68 Z1853 68),(R (R Z5773 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,Z6908,Z2677,Z2677⟩,⟨Z3546,(R (R Z7845 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3808,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1160 87),(R Z5322 u91 91),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2215,Z6074,Z2215,Z2215⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7184,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4288,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u94 94),(R (R (R Z5465 u42 42) u91 91) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2356 38),Z6340,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u57 Z3000 57),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4559 u42 42) u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5709 u42 42) u103 103) u106 106),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2504 u128 128),(R (R Z6652 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R Z3260 u128 128),(R (R Z7722 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z942 u23 23),Z5080,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5789,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2704,Z6940,Z2704,Z2704⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),Z5087,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u38 Z1937 38),Z5798,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2710,Z6965,Z2710,Z2710⟩⟩,⟨⟨Z175,Z3829,Z175,Z175⟩,⟨(R u87 Z1165 87),Z5332,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2221,Z6092,Z2221,Z2221⟩,⟨Z2878,Z7196,Z2878,Z2878⟩⟩,⟨⟨Z436,Z4296,Z436,Z436⟩,⟨Z1346,(R (R (R Z5470 u42 42) u91 91) u106 106),Z1346,Z1346⟩,⟨(R u78 Z2384 78),(R (R Z6348 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 Z3011 57),Z7465,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4566 u42 42) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R (R Z5714 u42 42) u103 103) u106 106),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6666,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3325,(R (R Z7732 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z5113,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2001,Z5837,Z2001,Z2001⟩,⟨(R u53 Z2735 53),Z7024,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3875,Z228,Z228⟩,⟨(R u87 Z1212 87),(R (R Z5378 u42 42) u106 106),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2248,Z6158,Z2248,Z2248⟩,⟨(R Z2910 u128 128),Z7263,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z546,(R Z4346 u91 91),Z546,Z546⟩,⟨(R Z1415 u32 32),(R Z5501 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2414 15),Z6430,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3074 u64 64),(R (R Z7521 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4585 u42 42) u106 106),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1765,(R Z5737 u103 103),Z1765,Z1765⟩,⟨Z2607,(R (R Z6710 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3413,Z7782,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5155 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2078 u102 102) u103 103),Z5866,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2753,Z7092,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),(R Z4132 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z5404,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2290 u106 106),Z6224,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2933 121),Z7304,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4388,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1485,(R (R Z5544 u42 42) u106 106),Z1485,Z1485⟩,⟨(R (R Z2452 u79 79) u103 103),Z6498,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3105,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z814 1),Z4684,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),(R (R Z5762 u42 42) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,(R (R Z6862 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3491,Z7827,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3784,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1115,Z5186,Z1115,Z1115⟩,⟨(R u121 Z2128 121),Z6022,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2788 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z384,Z4186,Z384,Z384⟩,⟨Z1312,(R Z5423 u91 91),Z1312,Z1312⟩,⟨Z2332,Z6298,Z2332,Z2332⟩,⟨(R u57 Z2950 57),(R (R Z7396 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4532 u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1566,Z5568,Z1566,Z1566⟩,⟨Z2481,Z6602,Z2481,Z2481⟩,⟨(R (R Z3207 u94 94) u128 128),Z7682,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z908,Z4723,Z908,Z908⟩,⟨(R u68 Z1862 68),(R (R Z5778 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2684,Z6914,Z2684,Z2684⟩,⟨Z3566,(R (R Z7852 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z5094 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u38 Z1945 38),Z5812,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2716,(R Z6997 u94 94),Z2716,Z2716⟩⟩,⟨⟨(R u1 Z182 1),Z3837,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1176 87),Z5338,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2230,Z6102,Z2230,Z2230⟩,⟨(R Z2885 u64 64),(R (R Z7214 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4309,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1358,(R Z5478 u91 91),Z1358,Z1358⟩,⟨Z2402,(R Z6364 u94 94),Z2402,Z2402⟩,⟨(R u57 Z3015 57),Z7476,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4570 u42 42) u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1694 65),(R Z5718 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6674,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5141 u103 103),Z1023,Z1023⟩,⟨(R u38 Z2032 38),Z5842,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u117 Z2739 117),Z7031,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3879,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1219 96),Z5383,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2264 u42 42),Z6170,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2917 57),Z7278,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4360 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1432 96),(R Z5507 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2418,(R (R Z6446 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3087,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z758,Z4604,Z758,Z758⟩,⟨Z1787,(R Z5748 u103 103),Z1787,Z1787⟩,⟨Z2611,Z6745,Z2611,Z2611⟩,⟨Z3420,Z7791,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1081,Z5166,Z1081,Z1081⟩,⟨(R Z2082 u102 102),Z5954,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 Z2757 53),Z7119,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4149 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),Z5408,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2294 u106 106),Z6234,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2937 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4404,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1497 u94 94),(R (R Z5548 u42 42) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2456,(R (R Z6530 u64 64) u128 128),Z2456,Z2456⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7622 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4690,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),(R (R Z5766 u42 42) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,(R (R Z6880 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3503,Z7834,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3791,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,Z5191,Z1125,Z1125⟩,⟨Z2193,Z6034,Z2193,Z2193⟩,⟨(R u53 Z2808 53),Z7170,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4259,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1322,(R Z5430 u91 91),Z1322,Z1322⟩,⟨Z2344,Z6314,Z2344,Z2344⟩,⟨(R u121 Z2973 121),Z7420,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4544 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1583 96),Z5576,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2487,(R (R Z6628 u64 64) u128 128),Z2487,Z2487⟩,⟨(R Z3233 u64 64),(R Z7688 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z915,Z4730,Z915,Z915⟩,⟨Z1871,(R (R Z5782 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2694,Z6924,Z2694,Z2694⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z5104 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u38 Z1950 38),Z5821,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u53 Z2722 53),Z7006,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3859,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1180 87),(R Z5369 u103 103),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2236,Z6122,Z2236,Z2236⟩,⟨Z2897,(R Z7252 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z499 15),(R Z4314 u91 91),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1366,(R Z5487 u91 91),Z1366,Z1366⟩,⟨Z2406,Z6394,Z2406,Z2406⟩,⟨(R u121 Z3036 121),(R (R Z7485 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4577 u42 42) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1706,(R Z5725 u103 103),Z1706,Z1706⟩,⟨Z2581,(R (R Z6686 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3357,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3722,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5147 u103 103),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2039,Z5852,Z2039,Z2039⟩,⟨(R u117 Z2743 117),Z7044,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z296 15),Z3883,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1224,Z5391,Z1224,Z1224⟩,⟨Z2273,Z6186,Z2273,Z2273⟩,⟨(R u57 Z2922 57),Z7287,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4364 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1444 u91 91),(R Z5535 u103 103),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2428,Z6466,Z2428,Z2428⟩,⟨Z3094,Z7554,Z3094,Z3094⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4646,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1805,(R (R Z5753 u42 42) u106 106),Z1805,Z1805⟩,⟨Z2635,Z6803,Z2635,Z2635⟩,⟨Z3430,(R (R Z7802 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3759,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1090,Z5170,Z1090,Z1090⟩,⟨(R u57 Z2099 57),Z5974,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R Z7134 u94 94),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4166,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1293,Z5412,Z1293,Z1293⟩,⟨Z2308,(R Z6254 u94 94),Z2308,Z2308⟩,⟨(R u121 Z2941 121),Z7364,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4414,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1507,Z5556,Z1507,Z1507⟩,⟨Z2463,(R Z6542 u94 94),Z2463,Z2463⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7642 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z882,Z4702,Z882,Z882⟩,⟨(R u4 Z1838 4),(R (R Z5770 u42 42) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2670,Z6892,Z2670,Z2670⟩,⟨Z3530,(R (R Z7841 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3801,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1156 87),(R (R (R Z5317 u42 42) u91 91) u106 106),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2207,Z6050,Z2207,Z2207⟩,⟨(R u53 Z2820 53),Z7179,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4274 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1334,(R (R Z5462 u91 91) u103 103),Z1334,Z1334⟩,⟨Z2348,Z6330,Z2348,Z2348⟩,⟨(R u121 Z2979 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4556 u42 42) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1638 96),Z5585,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2495,Z6642,Z2495,Z2495⟩,⟨Z3257,Z7714,Z3257,Z3257⟩⟩,⟨⟨(R Z938 u23 23),(R Z5077 u103 103),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u53 Z1885 53),(R (R Z5786 u42 42) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2698,(R (R Z6931 u64 64) u128 128),Z2698,Z2698⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),Z5108,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1986,Z5827,Z1986,Z1986⟩,⟨(R u53 Z2728 53),Z7016,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3866,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5374 u42 42) u106 106),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2240,Z6142,Z2240,Z2240⟩,⟨(R Z2906 u128 128),Z7259,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4336 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1397,(R Z5493 u91 91),Z1397,Z1397⟩,⟨(R u15 Z2410 15),Z6406,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3066,Z7509,Z3066,Z3066⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4581 u42 42) u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5731 u103 103),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2599,(R (R Z6698 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3376,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3729,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5151 u42 42) u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2050,Z5861,Z2050,Z2050⟩,⟨(R u117 Z2748 117),Z7079,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3914 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),Z5399,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2278,Z6210,Z2278,Z2278⟩,⟨(R u57 Z2929 57),Z7298,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4380 u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,(R Z5540 u103 103),Z1470,Z1470⟩,⟨(R Z2448 u103 103),Z6484,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R Z3101 u128 128),(R (R Z7565 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4674,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1816 u103 103),(R (R Z5758 u42 42) u106 106),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2649,(R (R Z6838 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3469,(R (R Z7817 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3776,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1101,Z5177,Z1101,Z1101⟩,⟨(R u121 Z2121 121),Z5994,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2781 117),Z7149,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4176,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,Z5417,Z1300,Z1300⟩,⟨Z2319,Z6284,Z2319,Z2319⟩,⟨(R u121 Z2945 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5562,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2472,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2472,Z2472⟩,⟨(R Z3182 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z890,Z4716,Z890,Z890⟩,⟨(R u68 Z1854 68),(R (R Z5774 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2679,Z6909,Z2679,Z2679⟩,⟨Z3547,(R (R Z7847 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3823,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1161 87),(R Z5325 u91 91),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2216,Z6077,Z2216,Z2216⟩,⟨(R u117 Z2843 117),Z7185,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4290,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R (R (R Z5466 u42 42) u91 91) u106 106),Z1338,Z1338⟩,⟨(R u38 Z2362 38),Z6342,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u57 Z3001 57),Z7455,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4560 u42 42) u106 106),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R (R Z5710 u42 42) u103 103) u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2505 u128 128),Z6654,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3261 u128 128),(R (R Z7726 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z943 u23 23),Z5081,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u38 Z1925 38),Z5792,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2705,Z6942,Z2705,Z2705⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R Z5088 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u38 Z1939 38),Z5800,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2713,(R (R Z6970 u64 64) u128 128),Z2713,Z2713⟩⟩,⟨⟨(R u1 Z176 1),Z3830,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1169 87),Z5333,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2222,Z6094,Z2222,Z2222⟩,⟨(R Z2880 u64 64),Z7198,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4305,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1347,(R (R (R Z5471 u42 42) u91 91) u106 106),Z1347,Z1347⟩,⟨(R u78 Z2390 78),Z6350,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u57 Z3012 57),(R (R Z7467 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4567 u42 42) u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u1 Z1663 1),(R (R (R Z5715 u42 42) u103 103) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6669 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3331,(R Z7738 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z5114,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2002,Z5838,Z2002,Z2002⟩,⟨(R u53 Z2736 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u38 Z244 38),Z3876,(R u38 Z244 38),(R u38 Z244 38)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R Z5379 u42 42) u106 106),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2252,Z6162,Z2252,Z2252⟩,⟨(R Z2911 u128 128),(R (R Z7264 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4350 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1419 u32 32),(R Z5502 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2415,Z6434,Z2415,Z2415⟩,⟨(R Z3075 u64 64),(R Z7522 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4586 u42 42) u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1770,(R Z5741 u103 103),Z1770,Z1770⟩,⟨Z2608,(R (R Z6712 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3415,Z7784,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R (R Z5156 u42 42) u106 106),Z1076,Z1076⟩,⟨(R (R Z2079 u102 102) u103 103),Z5867,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 Z2754 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4134,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),Z5405,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2291 u106 106),Z6226,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2934 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4398,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1487,(R (R Z5545 u42 42) u106 106),Z1487,Z1487⟩,⟨(R (R Z2453 u79 79) u103 103),Z6514,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7604 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4685,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1827 4),(R (R Z5763 u42 42) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2662,Z6871,Z2662,Z2662⟩,⟨Z3493,(R (R Z7829 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3786,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1118,Z5188,Z1118,Z1118⟩,⟨(R Z2131 u106 106),(R (R Z6026 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2805 u102 102),(R (R Z7166 u64 64) u128 128),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z387,Z4188,Z387,Z387⟩,⟨Z1313,(R Z5424 u91 91),Z1313,Z1313⟩,⟨Z2334,Z6302,Z2334,Z2334⟩,⟨(R u57 Z2951 57),(R (R Z7397 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4536 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u15 Z1569 15),Z5570,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2482,Z6606,Z2482,Z2482⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7684 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z911,Z4724,Z911,Z911⟩,⟨(R u68 Z1863 68),(R (R Z5779 u42 42) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2690,(R (R Z6916 u64 64) u128 128),Z2690,Z2690⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R Z5095 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u38 Z1946 38),Z5816,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2717,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u1 Z186 1),Z3840,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1177 87),Z5339,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2233,Z6110,Z2233,Z2233⟩,⟨Z2891,(R (R Z7226 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z478 78),Z4310,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1363,(R Z5479 u91 91),Z1363,Z1363⟩,⟨Z2403,Z6370,Z2403,Z2403⟩,⟨(R u121 Z3026 121),(R (R Z7478 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4572 u42 42) u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1698 65),(R Z5721 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6677,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3718,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5142 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u38 Z2033 38),Z5843,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u117 Z2740 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z277 u102 102),Z3880,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1221,Z5388,Z1221,Z1221⟩,⟨(R Z2266 u42 42),Z6174,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2918 57),Z7280,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4361 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1433 96),(R Z5508 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u15 Z2419 15),(R (R Z6448 u64 64) u128 128),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3088,Z7536,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z765 15),Z4608,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1789,(R Z5749 u103 103),Z1789,Z1789⟩,⟨Z2613,(R (R Z6747 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3422,(R (R Z7793 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3746,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1084,Z5167,Z1084,Z1084⟩,⟨Z2083,Z5962,Z2083,Z2083⟩,⟨(R u53 Z2758 53),Z7125,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4150 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1282 u91 91),Z5409,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2295,Z6242,Z2295,Z2295⟩,⟨(R u121 Z2938 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z599,Z4406,Z599,Z599⟩,⟨(R Z1498 u94 94),(R (R Z5549 u42 42) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2458,(R (R Z6532 u64 64) u128 128),Z2458,Z2458⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7626 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4692,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),(R (R Z5767 u42 42) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2667,(R (R Z6882 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3505,(R (R Z7836 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3792,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1126 u94 94),Z5192,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2194,Z6038,Z2194,Z2194⟩,⟨(R u53 Z2809 53),(R (R Z7171 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4271 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,(R (R (R (R Z5454 u42 42) u91 91) u103 103) u106 106),Z1328,Z1328⟩,⟨Z2345,Z6318,Z2345,Z2345⟩,⟨(R u121 Z2974 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4548 u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5582,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2489,Z6630,Z2489,Z2489⟩,⟨(R Z3234 u64 64),(R (R (R Z7696 u64 64) u94 94) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z916,Z4732,Z916,Z916⟩,⟨(R u53 (R u38 Z1874 38) 53),(R (R Z5783 u42 42) u106 106),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2695,Z6926,Z2695,Z2695⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R (R Z5105 u42 42) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1981,Z5822,Z1981,Z1981⟩,⟨(R u53 Z2724 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3860,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1181 87),(R Z5371 u103 103),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2237,Z6126,Z2237,Z2237⟩,⟨Z2898,(R Z7253 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4326 u91 91) u103 103),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1367,(R Z5490 u91 91),Z1367,Z1367⟩,⟨Z2407,(R (R Z6398 u64 64) u128 128),Z2407,Z2407⟩,⟨(R u121 Z3037 121),(R (R Z7487 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4578 u42 42) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1712,(R Z5728 u103 103),Z1712,Z1712⟩,⟨Z2582,(R (R Z6688 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3359,(R Z7763 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5148 u42 42) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z2044 38),Z5855,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u117 Z2744 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z304 u23 23),Z3884,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u96 Z1226 96),Z5393,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2274,Z6190,Z2274,Z2274⟩,⟨(R u57 Z2926 57),(R (R Z7289 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4366 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,(R Z5536 u103 103),Z1447,Z1447⟩,⟨Z2430,Z6470,Z2430,Z2430⟩,⟨Z3098,(R (R Z7556 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z797 78),Z4648,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1813 u103 103),(R (R Z5754 u42 42) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2639,(R (R Z6805 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3463,(R (R Z7807 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3762,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1093,Z5171,Z1093,Z1093⟩,⟨(R u57 Z2100 57),Z5978,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2762 53),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4168,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1294,Z5413,Z1294,Z1294⟩,⟨Z2313,Z6258,Z2313,Z2313⟩,⟨(R u121 Z2942 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4416,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1509,Z5557,Z1509,Z1509⟩,⟨Z2465,(R Z6546 u94 94),Z2465,Z2465⟩,⟨Z3158,(R Z7649 u94 94),Z3158,Z3158⟩⟩,⟨⟨Z885,Z4704,Z885,Z885⟩,⟨(R u68 Z1848 68),(R (R Z5771 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2671,(R (R Z6900 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3531,(R (R Z7842 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3803,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1157 87),(R Z5319 u91 91),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2210,Z6054,Z2210,Z2210⟩,⟨(R u117 Z2833 117),Z7180,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4275 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1335 u94 94),(R (R Z5463 u91 91) u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u38 Z2350 38),Z6334,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u121 Z2981 121),(R Z7449 u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4557 u42 42) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u96 Z1640 96),Z5586,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2498,Z6646,Z2498,Z2498⟩,⟨(R Z3258 u128 128),(R (R Z7717 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z940 u23 23),(R (R Z5078 u42 42) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u117 Z1914 117),(R (R Z5787 u42 42) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2699,Z6937,Z2699,Z2699⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),Z5109,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1988,Z5830,Z1988,Z1988⟩,⟨(R u53 Z2729 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3868,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1208 u32 32),(R (R Z5375 u42 42) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2241,Z6146,Z2241,Z2241⟩,⟨(R Z2907 u128 128),Z7260,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4338 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1398,(R Z5496 u91 91),Z1398,Z1398⟩,⟨(R u15 Z2411 15),(R Z6410 u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3068,(R (R Z7511 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4582 u42 42) u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1762 u106 106),(R Z5732 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2600,(R (R Z6700 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3378,(R (R Z7775 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3730,Z88,Z88⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5152 u42 42) u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2073,Z5862,Z2073,Z2073⟩,⟨(R u117 Z2750 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3935 u42 42) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),Z5401,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,Z6214,Z2285,Z2285⟩,⟨(R u121 Z2930 121),Z7299,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4381 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,(R Z5541 u103 103),Z1471,Z1471⟩,⟨(R (R Z2449 u79 79) u103 103),Z6486,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3102,(R (R Z7566 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u96 Z803 96),Z4676,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1817 u103 103),(R (R Z5759 u42 42) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2658,(R Z6845 u94 94),Z2658,Z2658⟩,⟨Z3470,(R (R Z7822 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3778,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,Z5181,Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z6002,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2783 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4180,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R (R Z5420 u91 91) u103 103),Z1302,Z1302⟩,⟨Z2320,Z6286,Z2320,Z2320⟩,⟨Z2946,(R (R Z7391 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z651 u79 79),(R Z4520 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5563,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2475 u64 64),(R (R (R Z6566 u64 64) u94 94) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3183,(R (R Z7672 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z895,Z4719,Z895,Z895⟩,⟨(R u68 Z1857 68),(R (R Z5775 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2680,Z6910,Z2680,Z2680⟩,⟨Z3548,(R (R Z7848 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3826,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1162 87),(R Z5326 u91 91),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2217,Z6078,Z2217,Z2217⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7187 u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4291,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u94 94),(R (R (R Z5467 u42 42) u91 91) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2371 u14 14) u42 42),(R (R Z6345 u64 64) u128 128),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R u57 Z3002 57),Z7457,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4562 u42 42) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R (R Z5711 u42 42) u103 103) u106 106),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R Z2506 u128 128),Z6658,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3263,Z7727,Z3263,Z3263⟩⟩,⟨⟨(R u87 Z956 87),Z5082,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u38 Z1926 38),Z5793,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2706,Z6943,Z2706,Z2706⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3601,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R Z5091 u91 91) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u38 Z1941 38),Z5801,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2714,(R (R Z6981 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u1 Z180 1),Z3833,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1172 87),Z5334,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2224,(R (R Z6098 u64 64) u128 128),Z2224,Z2224⟩,⟨(R Z2881 u64 64),Z7199,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),Z4306,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1349,(R (R (R Z5472 u42 42) u91 91) u106 106),Z1349,Z1349⟩,⟨(R (R Z2395 u102 102) u106 106),Z6358,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u57 Z3013 57),(R (R Z7473 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4568 u42 42) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1689 65),(R (R (R Z5716 u42 42) u103 103) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5138 u42 42) u103 103) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2003,Z5839,Z2003,Z2003⟩,⟨(R u117 Z2737 117),Z7028,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3877,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R Z5380 u42 42) u106 106),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2259,(R (R Z6166 u64 64) u128 128),Z2259,Z2259⟩,⟨(R u57 Z2914 57),(R (R Z7271 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4352 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1420 u32 32),(R Z5505 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u15 Z2416 15),Z6440,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3076,(R Z7523 u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4587 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1773,(R Z5743 u103 103),Z1773,Z1773⟩,⟨Z2609,(R (R Z6730 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3417,(R (R Z7786 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1077,Z5163,Z1077,Z1077⟩,⟨(R (R Z2080 u102 102) u103 103),Z5868,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u53 Z2755 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4136,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),Z5406,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2292 u106 106),(R (R Z6230 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2935 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4400,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1495 u94 94),(R (R Z5546 u42 42) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,Z6524,Z2454,Z2454⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7617 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4686,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),(R (R Z5764 u42 42) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2663,(R (R Z6873 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3495,(R (R Z7831 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3787,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1123 u94 94),Z5189,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,(R (R Z6028 u64 64) u128 128),Z2189,Z2189⟩,⟨Z2806,Z7167,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R Z4254 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,(R Z5428 u91 91),Z1316,Z1316⟩,⟨Z2336,Z6306,Z2336,Z2336⟩,⟨(R u57 Z2953 57),Z7408,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4540 u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u15 Z1572 15),Z5571,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2484,Z6622,Z2484,Z2484⟩,⟨Z3211,(R (R Z7686 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z913,Z4727,Z913,Z913⟩,⟨(R u68 Z1864 68),(R (R Z5780 u42 42) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2691,Z6917,Z2691,Z2691⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z5100 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u38 Z1947 38),Z5817,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2718,Z7003,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z202 65),Z3854,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1178 87),(R (R (R Z5363 u42 42) u103 103) u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2234,Z6114,Z2234,Z2234⟩,⟨Z2892,(R (R Z7237 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R Z490 u106 106),Z4311,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1364,(R Z5485 u91 91),Z1364,Z1364⟩,⟨Z2404,Z6374,Z2404,Z2404⟩,⟨(R u121 Z3027 121),(R (R Z7482 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4574 u42 42) u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1700 65),(R Z5723 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6678,Z2560,Z2560⟩,⟨Z3353,(R Z7756 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5145 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u38 Z2034 38),Z5848,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u117 Z2741 117),(R (R Z7035 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨(R u96 Z1222 96),Z5389,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2267,Z6178,Z2267,Z2267⟩,⟨(R u57 Z2920 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4362 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1438 96),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u15 Z2420 15),(R Z6454 u94 94),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3092,(R (R Z7538 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z767 15),Z4616,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1793,(R Z5750 u103 103),Z1793,Z1793⟩,⟨Z2623,(R (R Z6763 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3424,(R (R Z7795 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3756,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1087,Z5168,Z1087,Z1087⟩,⟨(R u57 Z2095 57),Z5966,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R (R Z7127 u64 64) u128 128),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4151 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1288,Z5410,Z1288,Z1288⟩,⟨Z2299,Z6246,Z2299,Z2299⟩,⟨(R u121 Z2939 121),(R Z7359 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4408,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1499,(R (R Z5550 u42 42) u106 106),Z1499,Z1499⟩,⟨Z2459,(R Z6534 u94 94),Z2459,Z2459⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7631 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z859,Z4696,Z859,Z859⟩,⟨(R u4 Z1836 4),(R (R Z5768 u42 42) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2668,(R (R Z6883 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3506,Z7837,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3793,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1127 u94 94),(R Z5313 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2196,Z6042,Z2196,Z2196⟩,⟨(R u53 Z2817 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4272 u103 103),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1329,(R (R Z5457 u91 91) u103 103),Z1329,Z1329⟩,⟨Z2346,Z6322,Z2346,Z2346⟩,⟨(R u121 Z2976 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4552 u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u87 Z1594 87),Z5583,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2491,Z6634,Z2491,Z2491⟩,⟨(R Z3235 u64 64),(R (R Z7704 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z917,(R Z5073 u91 91),Z917,Z917⟩,⟨(R u53 (R u38 Z1877 38) 53),(R (R Z5784 u42 42) u106 106),(R u53 (R u38 Z1877 38) 53),(R u53 (R u38 Z1877 38) 53)⟩,⟨Z2696,Z6928,Z2696,Z2696⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),Z5106,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1982,Z5824,Z1982,Z1982⟩,⟨(R u53 Z2725 53),Z7010,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R Z5372 u103 103),Z1182,Z1182⟩,⟨Z2238,(R Z6130 u94 94),Z2238,Z2238⟩,⟨Z2901,(R Z7254 u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4328 u91 91) u103 103),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1394,(R Z5491 u91 91),Z1394,Z1394⟩,⟨(R u15 Z2408 15),(R (R Z6400 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u121 Z3039 121),(R (R Z7488 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4579 u42 42) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u38 Z1724 38),(R Z5729 u103 103),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2585,Z6690,Z2585,Z2585⟩,⟨Z3373,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3726,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5149 u42 42) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u38 Z2046 38),Z5856,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u117 Z2745 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3885,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1228 96),Z5395,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2275,(R Z6194 u94 94),Z2275,Z2275⟩,⟨(R u57 Z2927 57),(R (R Z7291 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4368 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1455,(R Z5538 u103 103),Z1455,Z1455⟩,⟨Z2433,Z6474,Z2433,Z2433⟩,⟨(R Z3099 u128 128),(R (R Z7560 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4656,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1814 u103 103),(R (R Z5755 u42 42) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2645,Z6826,Z2645,Z2645⟩,⟨Z3465,(R (R Z7811 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3763,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1094,Z5174,Z1094,Z1094⟩,⟨(R u57 Z2102 57),Z5982,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z7142,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4170,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1296,Z5414,Z1296,Z1296⟩,⟨Z2316,Z6270,Z2316,Z2316⟩,⟨(R u121 Z2943 121),Z7383,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4418,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1518,Z5558,Z1518,Z1518⟩,⟨Z2467,(R Z6550 u94 94),Z2467,Z2467⟩,⟨(R Z3179 u64 64),(R (R (R Z7651 u64 64) u94 94) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z887,Z4706,Z887,Z887⟩,⟨(R u68 Z1851 68),(R (R Z5772 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2675,Z6902,Z2675,Z2675⟩,⟨Z3534,Z7843,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3806,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1158 87),(R Z5320 u91 91),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2212,(R Z6062 u94 94),Z2212,Z2212⟩,⟨(R u117 Z2834 117),Z7182,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4280,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1336 u94 94),(R (R (R Z5464 u42 42) u91 91) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2351,Z6338,Z2351,Z2351⟩,⟨Z2999,(R Z7450 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4558 u42 42) u106 106),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1649 96),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2503 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R Z3259 u128 128),Z7720,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z941,Z5079,Z941,Z941⟩,⟨(R u117 Z1917 117),(R (R Z5788 u42 42) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2703,Z6938,Z2703,Z2703⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z5111,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1995,Z5833,Z1995,Z1995⟩,⟨(R u53 Z2731 53),Z7022,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R Z5376 u42 42) u106 106),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2242,Z6150,Z2242,Z2242⟩,⟨Z2908,Z7261,Z2908,Z2908⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4340 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1403,(R Z5498 u91 91),Z1403,Z1403⟩,⟨Z2412,Z6418,Z2412,Z2412⟩,⟨Z3072,Z7513,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4583 u42 42) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5735 u103 103),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2601,(R (R Z6706 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3382,Z7779,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3732,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5153 u42 42) u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2076,Z5864,Z2076,Z2076⟩,⟨(R u117 Z2751 117),Z7086,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4126,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),Z5402,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2287,Z6218,Z2287,Z2287⟩,⟨(R u121 Z2931 121),Z7301,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4382 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,(R (R Z5542 u42 42) u106 106),Z1472,Z1472⟩,⟨(R Z2450 u79 79),(R (R Z6490 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3103 u128 128),(R (R Z7577 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4680,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1818,(R (R Z5760 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2659,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2659,Z2659⟩,⟨Z3471,Z7824,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3780,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1105,Z5182,Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z6006,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2784 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4182,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,(R (R (R Z5421 u42 42) u91 91) u106 106),Z1305,Z1305⟩,⟨Z2321,(R (R Z6290 u64 64) u128 128),Z2321,Z2321⟩,⟨(R u57 Z2947 57),Z7392,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4524 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1553,Z5564,Z1553,Z1553⟩,⟨(R Z2478 u64 64),(R (R (R Z6568 u64 64) u94 94) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R Z3205 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z897,Z4720,Z897,Z897⟩,⟨(R u68 Z1859 68),(R (R Z5776 u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2681,Z6911,Z2681,Z2681⟩,⟨Z3550,(R (R Z7850 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3827,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1163 87),(R (R Z5330 u42 42) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2219,Z6082,Z2219,Z2219⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7193,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4292,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u94 94),(R (R (R Z5468 u42 42) u91 91) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2377,(R (R Z6346 u64 64) u128 128),Z2377,Z2377⟩,⟨(R u57 Z3003 57),Z7458,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4564 u42 42) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R (R Z5712 u42 42) u103 103) u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6661,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3317,(R (R Z7729 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z967 u91 91),Z5084,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u38 Z1931 38),Z5794,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2707,(R (R Z6945 u64 64) u128 128),Z2707,Z2707⟩,Z3593⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31872 ok31872)
