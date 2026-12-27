import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s34783 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 7010609512704666730528) (lf 90117)) (node (lf 10773132748219717271556) (lf 954865381221548060) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12416589985) (lf 1035944469373550646) (lf 12416589985) (lf 12416589985)) (node (lf 57731273252903) (lf 7674701295563557027852) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7379454317793767374980) (lf 3441021) (lf 8560136018197622521894) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 9371756731943835041836) (lf 12550758563) (lf 12550758563)) (node (lf 119860392116362) (lf 117655797940300) (lf 119860392116362) (lf 119860392116362)) (node (lf 17114718439) (lf 7674701296663068655630) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 12080685108) (lf 990910677894496316) (lf 14161207443)) (node (lf 1466419) (lf 9297969756748374245422) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 9371981935014948159574) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872496542763149099064) (lf 8560136008302017871892) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 981886983751221386) (lf 116557159006292) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178115550791936065562) (lf 8264979113515059462196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350171) (lf 7674512144379207122956) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 7674566195271317061658) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3342681) (lf 7674737335355692335136) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 15033171996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953832472922519257092) (lf 126451891093558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1908841) (lf 5903624714399380570126) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 8926101532) (lf 7305757426680649449520) (lf 24740957921293)) (node (lf 103915460059301) (lf 8264979109117012951084) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027391120) (lf 123159530176596) (lf 14027391120) (lf 14027391120)) (node (lf 811091) (lf 6125012668180596998164) (lf 811091) (lf 811091))) (node (node (lf 954862087049461892) (lf 119855693643830) (lf 990900782826569796) (lf 954862087049461892)) (node (lf 93091568025198314593337380) (lf 9297996778346138517550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 1135033558257041510) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549821) (lf 7674539171474529533974) (lf 16980549821) (lf 16980549821))) (node (node (lf 12819112091) (lf 138546787581957) (lf 12819112091) (lf 12819112091)) (node (lf 33539064438813) (lf 126455917625396) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553499295956) (lf 6789095450437302304780) (lf 138553499295956) (lf 138553499295956)) (node (lf 3260711) (lf 7674674281662374150170) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3424615) (lf 7674638258362913259556) (lf 1105927)) (node (lf 3825541157) (lf 119854821228572) (lf 3825541157) (lf 3825541157)) (node (lf 963880284776317062) (lf 126456320278586) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811083) (lf 7010456380421731205134) (lf 811083) (lf 811083))) (node (node (lf 783705509597364358) (lf 94567060127788) (lf 999913478297354288) (lf 783705509597364358)) (node (lf 34637904994343) (lf 138550008840236) (lf 34637904994343) (lf 34637904994343)) (node (lf 14295916691) (lf 126458870415456) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 7969714097152671875092) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410071) (lf 1135009369605242938) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424759956) (lf 9371900848231422787630) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 936849884207251512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9408965512754617893054) (lf 7674593214670058078230) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966841487) (lf 1135001672419213340) (lf 14966841487) (lf 14966841487)) (node (lf 16980091053) (lf 9298167918430513791028) (lf 16980091053) (lf 16980091053)) (node (lf 123710025212121) (lf 990879888347234316) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522869) (lf 999917874867535898) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598057) (lf 3359091) (lf 1044956070835716132) (lf 598057)) (node (lf 3154485291) (lf 8043564137036567134252) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 9298167921729048674362) (lf 14027399367) (lf 14027399367)) (node (lf 1024109) (lf 6936723447322287325198) (lf 1024109) (lf 1024109))) (node (node (lf 10805715085) (lf 95666437537838) (lf 990906279579484216) (lf 10805715085)) (node (lf 8781442908838841073806) (lf 9298140892434703007788) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307530437) (lf 8486511196778003169364) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147447) (lf 7674638249566820237332) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942553) (lf 14362001415) (lf 14563942553) (lf 14563942553)) (node (lf 66524279136309) (lf 9371981913024715604014) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441764505) (lf 6493893502061884063756) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293449) (lf 7674701301061115166742) (lf 3293449) (lf 3293449))) (node (node (lf 1319065) (lf 98964099989532) (lf 1319065) (lf 1319065)) (node (lf 17114325167) (lf 119852807847990) (lf 17114325167) (lf 17114325167)) (node (lf 8302034753247350751392) (lf 7674638245168773726220) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162431) (lf 990883188224344096) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 155655) (lf 3457357) (lf 7969840204539308245024) (lf 155655)) (node (lf 12148056227) (lf 102262634922012) (lf 12148056227) (lf 12148056227)) (node (lf 855787295642878112) (lf 1035945568885194806) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 135805726957799) (lf 7674728317161321299980) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1812062219) (lf 3359103) (lf 990906278371524646) (lf 1812062219)) (node (lf 33538393350181) (lf 954857684640120876) (lf 33538393350181) (lf 33538393350181)) (node (lf 12248998395249496195084) (lf 1035947767908483148) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7047094321) (lf 990906276760911886) (lf 7047094321) (lf 7047094321))) (node (node (lf 1220629) (lf 1008905279020367879) (lf 1044957171957956668) (lf 1220629)) (node (lf 12550840499) (lf 11677384750) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834291348) (lf 8486511200076538052698) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007675) (lf 8560145015501272629268) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 981902372551442439) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 12080218164) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 5682272791614206427148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490077) (lf 8560009910810986151962) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3473755) (lf 7969930276531855818784) (lf 1335443)) (node (lf 127005338427555) (lf 17046683676) (lf 127005338427555) (lf 127005338427555)) (node (lf 14295802051) (lf 139646433427510) (lf 14295802051) (lf 14295802051)) (node (lf 8121032777) (lf 6936642382528994508814) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000833945388945089052676) (lf 8053293061) (lf 999902483180912688) (lf 81000833945388945089052676)) (node (lf 130304007577765) (lf 11543347244) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 139652204838996) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 7010456383720266088468) (lf 2023669) (lf 2023669))) (node (node (lf 10256777027746147745798) (lf 138547525812278) (lf 8560262135479863541828) (lf 10256777027746147745798)) (node (lf 101716973740197) (lf 95665565302830) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631495) (lf 855760901658624012) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104127525053) (lf 6789122477532624715798) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14966595735) (lf 139647037456504) (lf 14966595735) (lf 14966595735)) (node (lf 68723570810925) (lf 8265096207105371308084) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114603743) (lf 7969687071156861091852) (lf 17114603743) (lf 17114603743)) (node (lf 3457325) (lf 7674692296060883664922) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3391851) (lf 7010591500505180471332) (lf 581639)) (node (lf 7046897705) (lf 1135030259721961500) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 7896161328929044070458) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 6493974567954688507918) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 94567060308012) (lf 1044956071641022512) (lf 3288473615)) (node (lf 34637770711055) (lf 954857687056285740) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 15436021862) (lf 14698569923) (lf 14698569923)) (node (lf 8389566517) (lf 6789140490831622602772) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972893717) (lf 622599) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930803) (lf 963865985822670894) (lf 34638441930803) (lf 34638441930803)) (node (lf 66526963769431) (lf 936852084841119804) (lf 66526963769431) (lf 66526963769431)) (node (lf 17047716064) (lf 6936768487716607623190) (lf 17047716064) (lf 17047716064))) (node (node (lf 999903581619568782) (lf 981880382318559260) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 34638576148527) (lf 1135006070466347060) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025179297) (lf 6936714439023520940044) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211577) (lf 6936714450018637217824) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384583) (lf 3252619) (lf 990888686185218086) (lf 1384583)) (node (lf 3154468899) (lf 9297942734051098345516) (lf 3154468899) (lf 3154468899)) (node (lf 14564270277) (lf 9372080998813587701818) (lf 14564270277) (lf 14564270277)) (node (lf 8389500973) (lf 999890386271125518) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027202705) (lf 11678031918) (lf 1044956072177893432) (lf 14027202705)) (node (lf 1450033) (lf 9371954890327439704108) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 9371981933915436531796) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 7010591491709087449108) (lf 7986798679) (lf 7986798679))) (node (node (lf 50029725442067) (lf 15436144742) (lf 50029725442067) (lf 50029725442067)) (node (lf 66524279119897) (lf 837768490630168628) (lf 66524279119897) (lf 66524279119897)) (node (lf 8265118743802991411352) (lf 7969633027961332547596) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3260685) (lf 7674737329858134196246) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 5100716060) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 138546787221558) (lf 17114325179) (lf 17114325179)) (node (lf 16443613417) (lf 7010591487311040937996) (lf 16443613417) (lf 16443613417)) (node (lf 3350935) (lf 7010555469509138186272) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 7674701306558673305632) (lf 286739)) (node (lf 12148121765) (lf 117653516156956) (lf 12148121765) (lf 12148121765)) (node (lf 13356277955) (lf 1008926169741606966) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 7969885229540465754124) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624254603) (lf 3473791) (lf 1044956070969933862) (lf 13624254603)) (node (lf 59926403915789) (lf 1035922479140749356) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 1135030259721961548) (lf 1712209) (lf 1712209)) (node (lf 1657384043480219696) (lf 5903633724897170210836) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 83417800140907063963435012) (lf 102263507337270) (lf 999913479236878398) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 1008901980485500974) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 9298194960918998990938) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 990910675210141716) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477269) (lf 1135024762768031830) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150620029082) (lf 1035926877187440692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 6936651388628737638412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277089) (lf 999890387076431898) (lf 3277089) (lf 3277089)))) (node (node (node (lf 106501) (lf 3375457) (lf 990910676015448096) (lf 106501)) (node (lf 1035923583082487942) (lf 981902372551442460) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 56630687899719) (lf 1008908577555447866) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108541313192) (lf 990873291411587086) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 94567664820356) (lf 138546786828295) (lf 999903582692556848) (lf 94567664820356)) (node (lf 130304812884109) (lf 94566053675052) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933395) (lf 14362280022) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 8559982885914686996500) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 139647037456438) (lf 8560262142076933308496) (lf 10268893331)) (node (lf 99517816152213) (lf 119858445107246) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 855771896774901792) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529086) (lf 7674566193072293806102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819062935) (lf 94561624227868) (lf 12819062935) (lf 12819062935)) (node (lf 12685107381) (lf 8265105214304626065460) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 6125039685380314759180) (lf 17114587351) (lf 17114587351)) (node (lf 3178801) (lf 8560136011600552755226) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3285391) (lf 7674692301558441803812) (lf 1630343)) (node (lf 15637749927) (lf 1144040757645852700) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 8265105217603160948794) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 7305631307199385174030) (lf 2056431) (lf 2056431))) (node (node (lf 5435957261) (lf 1008900880973791239) (lf 990895284463042616) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 8265105209906579554348) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369429) (lf 17046683768) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549813) (lf 7674584206371291693076) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 119855827861580) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930775) (lf 8486484154289517969454) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769417) (lf 120959030550590) (lf 66526963769417) (lf 66526963769417)) (node (lf 3416479) (lf 6936804516513626652694) (lf 3416479) (lf 3416479))) (node (node (lf 53328528777241) (lf 1144009971319816220) (lf 53328528777241) (lf 53328528777241)) (node (lf 1432179320012849198) (lf 12482723894) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 123709890961569) (lf 6789149493632830849036) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359035) (lf 999889287967440928) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384581) (lf 3449251) (lf 7674674288259443916838) (lf 1384581)) (node (lf 3959775243) (lf 810742496027377708) (lf 3959775243) (lf 3959775243)) (node (lf 15638143177) (lf 15033172044) (lf 15638143177) (lf 15638143177)) (node (lf 16980484269) (lf 999895883829346318) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812111379) (lf 981880385204600878) (lf 990896384243122236) (lf 1812111379)) (node (lf 3288702993) (lf 9372080991117006307372) (lf 3288702993) (lf 3288702993)) (node (lf 134704738771141) (lf 8486484176279750525014) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783959) (lf 999900282278576148) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738707979) (lf 16912523388) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622761) (lf 1008905279020384308) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627771322520) (lf 5903624713299868942348) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3293455) (lf 8560226081394077073430) (lf 3293455) (lf 3293455))) (node (node (lf 12013838499) (lf 119852807667740) (lf 12013838499) (lf 12013838499)) (node (lf 12819308705) (lf 14630469686) (lf 12819308705) (lf 12819308705)) (node (lf 16443580581) (lf 990893082486964236) (lf 16443580581) (lf 16443580581)) (node (lf 3195205) (lf 999895885037305888) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 7305793446681575456800) (lf 1204357)) (node (lf 56628540153895) (lf 139646433067036) (lf 56628540153895) (lf 56628540153895)) (node (lf 14161600707) (lf 1144034160575987766) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365787996358) (lf 999913475881435148) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 11476885643) (lf 94566925828124) (lf 999900284157624368) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 837764093791649836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223433) (lf 139646433427532) (lf 6510223433) (lf 6510223433)) (node (lf 958515) (lf 7674521155976508391444) (lf 958515) (lf 958515))) (node (node (lf 117110136283283) (lf 1089590) (lf 122060556189758) (lf 117110136283283)) (node (lf 33538930286613) (lf 1144009971319881774) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110882003) (lf 9372081016405773746266) (lf 122610110882003) (lf 122610110882003)) (node (lf 1711436586065756220) (lf 1044957169273602068) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10478020867438799962124) (lf 119855693889626) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548349) (lf 116560312827956) (lf 1548349) (lf 1548349)) (node (lf 123160135155924) (lf 8559964867118130970636) (lf 123160135155924) (lf 123160135155924)) (node (lf 3260709) (lf 990888685379911706) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1155205) (lf 3490145) (lf 1044956070567280672) (lf 1155205)) (node (lf 3288670247) (lf 1135024762163740700) (lf 3288670247) (lf 3288670247)) (node (lf 12027736550504451858438) (lf 116560715481146) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 892971) (lf 7305586271203111387150) (lf 892971) (lf 892971))) (node (node (lf 9961448974183116652550) (lf 139646432673799) (lf 8560172052492199690288) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 119858310889516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586579) (lf 126458467762266) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 6789122476433113088020) (lf 2056371) (lf 2056371))) (node (node (lf 963853893275631750) (lf 954865384510095418) (lf 1044956074325377112) (lf 963853893275631750)) (node (lf 134702591025301) (lf 138550143057966) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 846773493613166640) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783967) (lf 7674584207470803320854) (lf 17114783967) (lf 17114783967))) (node (node (lf 14966841499) (lf 954857684640038940) (lf 14966841499) (lf 14966841499)) (node (lf 139100906021045) (lf 8486484157588052852788) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769360) (lf 7010483400919983849484) (lf 193520556769360) (lf 193520556769360)) (node (lf 3309873) (lf 990906277566218266) (lf 3309873) (lf 3309873)))) (node (node (node (lf 335889) (lf 3457393) (lf 999903581887250468) (lf 335889)) (node (lf 12416589993) (lf 783720896786710572) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 8265123232001670463546) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 8560009904213916385294) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 1135001673158066220) (lf 990896383974686776) (lf 9731956877)) (node (lf 105015105872015) (lf 9371909854331165917228) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308436063486623764) (lf 9371909876321398472788) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 990883187419037716) (lf 2023543) (lf 2023543))) (node (node (lf 10805780629) (lf 14227767301) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 8486511175887282241582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297584074776) (lf 138003474939984) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178761) (lf 7674692293861860409366) (lf 3178761) (lf 3178761))) (node (node (lf 1297089471455658008) (lf 954862082686615580) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12819325103) (lf 1135009369000722486) (lf 12819325103) (lf 12819325103)) (node (lf 15101272273) (lf 990883186882166796) (lf 15101272273) (lf 15101272273)) (node (lf 3506491) (lf 6936723457217891975200) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646737) (lf 3219847) (lf 7674692302657953431590) (lf 1646737)) (node (lf 11611234443) (lf 8043591158634331406380) (lf 11611234443) (lf 11611234443)) (node (lf 6107521091) (lf 17046683724) (lf 6107521091) (lf 6107521091)) (node (lf 909359) (lf 7674692289463813898254) (lf 909359) (lf 909359))) (node (node (lf 12013707411) (lf 1144009971924451374) (lf 7969930291925018607676) (lf 12013707411)) (node (lf 11879702673) (lf 98967723868206) (lf 11879702673) (lf 11879702673)) (node (lf 121510330671253) (lf 9298167937122211463254) (lf 121510330671253) (lf 121510330671253)) (node (lf 66527500640313) (lf 7674692292762348781588) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111115) (lf 17046683655) (lf 14698111115) (lf 14698111115)) (node (lf 33539064422427) (lf 1144013269854765108) (lf 33539064422427) (lf 33539064422427)) (node (lf 1558312547386998810) (lf 6789068428839538032652) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3293461) (lf 6493974574551758274586) (lf 3293461) (lf 3293461))) (node (node (lf 801734203301724323) (lf 138546787041308) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12685090977) (lf 16912449590) (lf 12685090977) (lf 12685090977)) (node (lf 129757942939812) (lf 7969840193544191967244) (lf 129757942939812) (lf 129757942939812)) (node (lf 3211591) (lf 7674674284960909033504) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 7231970441589584003104) (lf 155653)) (node (lf 95119098552483) (lf 963872580610506780) (lf 95119098552483) (lf 95119098552483)) (node (lf 1515697) (lf 116556286296118) (lf 1515697) (lf 1515697)) (node (lf 108203214782563847118798918) (lf 990896381021896716) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1138699) (lf 3473789) (lf 7674701309857208188966) (lf 1138699)) (node (lf 12550758539) (lf 837764092583657516) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 1135024762163740748) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 990896381156114446) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 954862085975212084) (lf 999917877149237308) (lf 12013756563)) (node (lf 3691421747) (lf 9371756733043346669614) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 1135024762164019286) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1024123) (lf 7674701299961603538964) (lf 1024123) (lf 1024123))) (node (node (lf 18143888236565) (lf 1135023663256404052) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124557991190806554) (lf 837768494790950964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733439131) (lf 990873291277369356) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277079) (lf 7969714100451206758426) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3359067) (lf 7969885240535582031904) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 15435874332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953868501719538221060) (lf 1135033558256894006) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121032807) (lf 6051198666989325418510) (lf 8121032807) (lf 8121032807))) (node (node (lf 42333143965709) (lf 1105948) (lf 7674692308155511570480) (lf 42333143965709)) (node (lf 95119232770189) (lf 837764096744439852) (lf 95119232770189) (lf 95119232770189)) (node (lf 15034097808) (lf 126458065109076) (lf 15034097808) (lf 15034097808)) (node (lf 811059) (lf 6493947549655459119124) (lf 811059) (lf 811059))) (node (node (lf 954862087250813060) (lf 119855827861558) (lf 8560181070686570725444) (lf 954862087250813060)) (node (lf 93091568025198314593337364) (lf 9371783754641110941742) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 1144040757646000230) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980484317) (lf 990876590483390486) (lf 16980484317) (lf 16980484317))) (node (node (lf 14966595739) (lf 138547391594616) (lf 14966595739) (lf 14966595739)) (node (lf 68723570860077) (lf 12080578612) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195735) (lf 6936669403027247153164) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375405) (lf 990893083426488346) (lf 3375405) (lf 3375405)))) (node (node (node (lf 122887) (lf 3457383) (lf 990888686051000356) (lf 122887)) (node (lf 7046766629) (lf 1135026961187029020) (lf 7046766629) (lf 7046766629)) (node (lf 1035937878814244998) (lf 12483231802) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811051) (lf 7674539167076483022862) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 837764097616855084) (lf 8560226095687728234544) (lf 1187857)) (node (lf 26941189316623) (lf 139649520484396) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 15033368672) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 990879888884105236) (lf 8121131093) (lf 8121131093))) (node (node (lf 5972893719) (lf 1135009369739460666) (lf 5972893719) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 8043744282121173909550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 120958627897400) (lf 1777753) (lf 1777753)) (node (lf 2089213) (lf 7969741119849947774998) (lf 2089213) (lf 2089213))) (node (node (lf 855771900466610318) (lf 1144008871808172060) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 139100905971885) (lf 9371954894725486215220) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321437) (lf 999887087601975308) (lf 15101321437) (lf 15101321437)) (node (lf 3424567) (lf 122060555894810) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605869320014184452) (lf 3391859) (lf 6789194543922755797030) (lf 79791760605869320014184452)) (node (lf 3020251171) (lf 8264925065921484406828) (lf 3020251171) (lf 3020251171)) (node (lf 14564270279) (lf 9371954898024021098554) (lf 14564270279) (lf 14564270279)) (node (lf 893005) (lf 7305658328797149446158) (lf 893005) (lf 893005))) (node (node (lf 11879456909) (lf 95666571755566) (lf 999913478834225208) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 9371927868729675431980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530389) (lf 9298167936022699835476) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800679) (lf 990888684977258516) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 14362402902) (lf 14564139161) (lf 14564139161)) (node (lf 66524279136297) (lf 1135002771931463726) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509769) (lf 6789041407241773760524) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326217) (lf 990896381692985366) (lf 3326217) (lf 3326217))) (node (node (lf 1319057) (lf 1135006070465789980) (lf 1319057) (lf 1319057)) (node (lf 2089151) (lf 123151745384502) (lf 2089151) (lf 2089151)) (node (lf 843875) (lf 990888684440387596) (lf 843875) (lf 843875)) (node (lf 3244351) (lf 8560036935707285307424) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 990895282852429856) (lf 155659)) (node (lf 99517413531813) (lf 1135009369000722460) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 117655797940278) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 7969876222341210996748) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9597722763) (lf 3383707) (lf 999913477626265638) (lf 9597722763)) (node (lf 26941055082509) (lf 963864884029079596) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386380) (lf 119854821228620) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1657385143260479568) (lf 999913476015652878) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 29139004465171) (lf 1135006071070359604) (lf 7969876249829001691198) (lf 29139004465171)) (node (lf 12148170915) (lf 954858784151748654) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 9298167939321234718810) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 990900779605344276) (lf 2072827) (lf 2072827))) (node (node (lf 33537051025429) (lf 1008923970718318597) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399583387) (lf 954862082686812212) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 5903633720499123699724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 990882088310046746) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3490139) (lf 990906277968871456) (lf 1597587)) (node (lf 783718705347707014) (lf 116556286296092) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14295834821) (lf 1144052852273938486) (lf 14295834821) (lf 14295834821)) (node (lf 8121032745) (lf 7010429358823966933006) (lf 8121032745) (lf 8121032745))) (node (node (lf 774698310208405636) (lf 8053293063) (lf 8560136023695180660784) (lf 774698310208405636)) (node (lf 103915460010125) (lf 954857684640301100) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 119861129461846) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 7674539170375017906196) (lf 2056437) (lf 2056437))) (node (node (lf 84023517546404981246148614) (lf 139646432886789) (lf 1044956073117417542) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 1144009971320061998) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976631447) (lf 138003474382860) (lf 122609976631447) (lf 122609976631447)) (node (lf 9335178535360133824700) (lf 6936696430122569564182) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966595727) (lf 1144052852743716988) (lf 14966595727) (lf 14966595727)) (node (lf 68723570810909) (lf 8486457135990288580660) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612375) (lf 990876589812301836) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522861) (lf 7969840201240773361690) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1171591) (lf 3441003) (lf 7674674287159932289060) (lf 1171591)) (node (lf 11342766245) (lf 1144037459110920220) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 8265096210403906191418) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 6789122473134578204686) (lf 2056429) (lf 2056429))) (node (node (lf 5435957263) (lf 11543814188) (lf 7010609525898806263864) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 9298113870836938735660) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569875) (lf 138553901154406) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 6936714443421567451156) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825475609) (lf 1105996) (lf 3825475609) (lf 3825475609)) (node (lf 31339772796967) (lf 9298122879135705120814) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 972880880249536572) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 7674638250666331865110) (lf 3162371) (lf 3162371))) (node (node (lf 999903581619536014) (lf 1008901980485435420) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 69823216705591) (lf 1144013269855305780) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321425) (lf 7674584201973245181964) (lf 15101321425) (lf 15101321425)) (node (lf 3227961) (lf 7010501426313609642016) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646727) (lf 3375481) (lf 999895885439959078) (lf 1646727)) (node (lf 3959808043) (lf 9371729710346070769708) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 14227767372) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 6936768483318561112078) (lf 7315497005) (lf 7315497005))) (node (node (lf 7674638256168252850316) (lf 11678048302) (lf 1044957171689521208) (lf 7674638256168252850316)) (node (lf 3288719405) (lf 9371981911925203976236) (lf 3288719405) (lf 3288719405)) (node (lf 121510599237829) (lf 1144030862041350228) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986798647) (lf 7674674278363839266836) (lf 7986798647) (lf 7986798647))) (node (node (lf 32437539397643) (lf 983045) (lf 32437539397643) (lf 32437539397643)) (node (lf 11511025036863824265240) (lf 98961147215924) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905638552) (lf 990869992742436876) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293453) (lf 7969930271034297679894) (lf 3293453) (lf 3293453))) (node (node (lf 2617548835) (lf 442396) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 139646433067062) (lf 17114325167) (lf 17114325167)) (node (lf 15906709701) (lf 7231952416195958210572) (lf 15906709701) (lf 15906709701)) (node (lf 3547567) (lf 7674638256163890004000) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 7969849211738563002400) (lf 548883)) (node (lf 6641602578041397330052) (lf 123151745384476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 1035947767908483126) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 990900779068473356) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3506559) (lf 6936804530807277813808) (lf 10403045515)) (node (lf 90671650296583557193433100) (lf 94566053494828) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448841) (lf 1144037459110920268) (lf 5436448841) (lf 5436448841)) (node (lf 974965) (lf 6493929535256949604372) (lf 974965) (lf 974965))) (node (node (lf 83418980732527781374738436) (lf 5100716037) (lf 8560226103384309628990) (lf 83418980732527781374738436)) (node (lf 837768498751226002) (lf 1035923578652377134) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12618104419557713788998) (lf 9371981937213971415130) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072701) (lf 999917874464882708) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477261) (lf 1135024762902249558) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224227824150619963546) (lf 98964100186164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890978005) (lf 7010438364923710062604) (lf 123709890978005) (lf 123709890978005)) (node (lf 3178789) (lf 6936768489915630878746) (lf 3178789) (lf 3178789)))) (node (node (node (lf 172037) (lf 3408225) (lf 999917875270189088) (lf 172037)) (node (lf 1035923583015338118) (lf 1008923970718318620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027664485213765386246) (lf 102262635069498) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909421) (lf 5903633721598635327502) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 138547525812252) (lf 7674728336952530599984) (lf 1171471)) (node (lf 6936768500368374268044) (lf 1135001672419475500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 138552827412566) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 6051252713483388846100) (lf 2023635) (lf 2023635))) (node (node (lf 118207768879251) (lf 102263507484730) (lf 122060556337232) (lf 118207768879251)) (node (lf 103916265447573) (lf 123156980039726) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 972865487086747680) (lf 135804653068439) (lf 135804653068439)) (node (lf 1720444884832141374) (lf 7969714098252183502870) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14966546583) (lf 837764092583575580) (lf 14966546583) (lf 14966546583)) (node (lf 12685107373) (lf 9298122882434240004148) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621479638) (lf 6493974566855176880140) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3211569) (lf 990896381961420826) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598023) (lf 3375473) (lf 999902482375606308) (lf 598023)) (node (lf 11879653541) (lf 138546787581980) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 963872582892437562) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 7674566188674247294990) (lf 1958091) (lf 1958091))) (node (node (lf 3288604689) (lf 1008900883591462956) (lf 999902483717783608) (lf 3288604689)) (node (lf 97318524510351) (lf 8486466138791496826924) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 139654889193596) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007253) (lf 8560027921910960783380) (lf 2007253) (lf 2007253))) (node (node (lf 10805780631) (lf 8926462028) (lf 10805780631) (lf 10805780631)) (node (lf 31339772698647) (lf 981880384332185646) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769369) (lf 122058542178366) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 7674674279463350894614) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777233) (lf 837768490630152220) (lf 53328528777233) (lf 53328528777233)) (node (lf 1432213954964701238) (lf 981886979388424246) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 15101305041) (lf 6936723446222775697420) (lf 15101305041) (lf 15101305041)) (node (lf 3391803) (lf 8560027928508030550048) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646725) (lf 3473785) (lf 990893084231794726) (lf 1646725)) (node (lf 11745468587) (lf 98967589650476) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 15435874380) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 6936804512115580141582) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1035923580733145134) (lf 999903583497863228) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 810743594062610478) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307415701) (lf 9298140915524447191126) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 8560117993903508357140) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 16912539772) (lf 12550627475) (lf 12550627475)) (node (lf 12416622745) (lf 1035926877187260468) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 6051198665889813790732) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 990910675344359446) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 123151745204252) (lf 11476983971) (lf 11476983971)) (node (lf 1564857) (lf 15033172022) (lf 1564857) (lf 1564857)) (node (lf 15637979301) (lf 7010609501709550452748) (lf 15637979301) (lf 15637979301)) (node (lf 3260741) (lf 8560081971703559094304) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 7674728328156437577760) (lf 1335429)) (node (lf 30239724199971) (lf 14227767324) (lf 30239724199971) (lf 30239724199971)) (node (lf 945866985711370435) (lf 1035951066443415606) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1108016365787996326) (lf 990910674673270796) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 13624369291) (lf 3624108037) (lf 8560118009296671146032) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 102266124582956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223377) (lf 1144052852273938508) (lf 6510223377) (lf 6510223377)) (node (lf 974947) (lf 990874391325884436) (lf 974947) (lf 974947))) (node (node (lf 117110136316053) (lf 442375) (lf 1044956072580546622) (lf 117110136316053)) (node (lf 64325524332597) (lf 102266258800686) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441748119) (lf 9298194964217533874272) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065690684) (lf 5903651740395191353366) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10478020865789331144716) (lf 119855828107354) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 33539064504365) (lf 117659824472116) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520916) (lf 5903651734897633214476) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3309861) (lf 999895884634652698) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1220741) (lf 3514795) (lf 1044957170078908448) (lf 1220741)) (node (lf 3825541159) (lf 1144031961552699420) (lf 3825541159) (lf 3825541159)) (node (lf 118210990497987) (lf 117660227125306) (lf 118210990497987) (lf 118210990497987)) (node (lf 909411) (lf 7674521152677973508110) (lf 909411) (lf 909411))) (node (node (lf 1215997189231337478) (lf 139647037456412) (lf 7674737344151785357360) (lf 1215997189231337478)) (node (lf 8707709974640019669132) (lf 123156845821996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 14630715482) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 6936696429023057936404) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 981886982274367546) (lf 1044957173837004888) (lf 1253401)) (node (lf 103915996881045) (lf 139649654702126) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 1130506872374657072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114718431) (lf 6789149499130388987926) (lf 17114718431) (lf 17114718431))) (node (node (lf 12819030159) (lf 1008900880973791260) (lf 12819030159) (lf 12819030159)) (node (lf 139100906021037) (lf 981883682867068980) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556769312) (lf 7305631306099873546252) (lf 193520556769312) (lf 193520556769312)) (node (lf 3375413) (lf 999913476820959258) (lf 3375413) (lf 3375413)))) (node (node (node (lf 598033) (lf 3482023) (lf 7674728330355460833316) (lf 598033)) (node (lf 15637815465) (lf 6862972516317008347180) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 981886981401952314) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 6125057700878335901710) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 1144008872278605868) (lf 999903583229427768) (lf 10805715087)) (node (lf 131403384938639) (lf 8265123224305089069100) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308434414017740820) (lf 8265123246295321624660) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523817079) (lf 6789194534027151147028) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 14228168788) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 9298167915131978907694) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048137830297449857048) (lf 120960775381080) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3211529) (lf 7969840199041750106134) (lf 3211529) (lf 3211529))) (node (node (lf 1297089471455658000) (lf 963869282075574300) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1564859) (lf 1144016568389681206) (lf 1564859) (lf 1564859)) (node (lf 123709622460577) (lf 6936768482219049484300) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522875) (lf 7010510433512864399392) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384601) (lf 3375485) (lf 7969840207837843128358) (lf 1384601)) (node (lf 11745452195) (lf 8264952087519248678956) (lf 11745452195) (lf 11745452195)) (node (lf 6107521035) (lf 963886874261880908) (lf 6107521035) (lf 6107521035)) (node (lf 8523735143) (lf 7969840194643703595022) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 98964972421172) (lf 990906279847919676) (lf 14161191059)) (node (lf 11879686313) (lf 7822230230848925761582) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206549) (lf 9371954913417183887446) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872496543863466164312) (lf 7969840197942238478356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14698373275) (lf 17046757502) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 102266661453876) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 6936642381429482881036) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326229) (lf 6789122479731647971354) (lf 3326229) (lf 3326229))) (node (node (lf 1351717) (lf 139646432886812) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 17046683702) (lf 1548473) (lf 1548473)) (node (lf 134155989450916) (lf 990895281510252556) (lf 134155989450916) (lf 134155989450916)) (node (lf 3227975) (lf 7969822190140798730272) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 7305757417884556427296) (lf 548869)) (node (lf 99517413499043) (lf 981886979388424220) (lf 99517413499043) (lf 99517413499043)) (node (lf 1515681) (lf 1144030862041055286) (lf 1515681) (lf 1515681)) (node (lf 108203214782563847118798886) (lf 999903580276637708) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1006739467) (lf 3506557) (lf 990896382766727206) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 94563100704812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 1144031961552699468) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 999903580410855438) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 981883683739484212) (lf 122060556173372) (lf 14161240211)) (node (lf 3959857203) (lf 837765192095285294) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 1144031961552978006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040507) (lf 990896381558767636) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236557) (lf 1144030862511161428) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 9297996781644673400884) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510733373595) (lf 999880490532110348) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293463) (lf 990879889286758426) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3391835) (lf 990900780410650656) (lf 1335435)) (node (lf 96218610196643) (lf 983068) (lf 96218610196643) (lf 96218610196643)) (node (lf 11953868503918762827780) (lf 1144040757645852726) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7047274569) (lf 6124985643284297842702) (lf 7047274569) (lf 7047274569))) (node (node (lf 42334217805837) (lf 116557158711324) (lf 7969840213335401267248) (lf 42334217805837)) (node (lf 103915460059277) (lf 9297996777246626889772) (lf 103915460059277) (lf 103915460059277)) (node (lf 123159329702032) (lf 14228062292) (lf 123159329702032) (lf 123159329702032)) (node (lf 679987) (lf 6789095454835348815892) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 8926462006) (lf 7969930296323065118788) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 11677564974) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441649815) (lf 9372081023002843512934) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980484285) (lf 6125039690877872898070) (lf 16980484285) (lf 16980484285))) (node (node (lf 10805764239) (lf 138546787581959) (lf 10805764239) (lf 10805764239)) (node (lf 68723570860061) (lf 138550545711156) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321435) (lf 7010456379322219577356) (lf 15101321435) (lf 15101321435)) (node (lf 3391789) (lf 999900282681229338) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3539303) (lf 999895885305741348) (lf 188423)) (node (lf 3825606697) (lf 1144034160575987740) (lf 3825606697) (lf 3825606697)) (node (lf 8486466154191170060422) (lf 138550948364346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 999883789201260558) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 837764097751072812) (lf 990910677089189936) (lf 1140973581)) (node (lf 34637904994319) (lf 7896161321232462676012) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 138553498501216) (lf 14430134467) (lf 14430134467)) (node (lf 8121131061) (lf 999887088138846228) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797333) (lf 1144016568994218042) (lf 2214797333) (lf 2214797333)) (node (lf 9002857884217955877012) (lf 8265105211006091182126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 120958628094008) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089185) (lf 990883187553255446) (lf 2089185) (lf 2089185))) (node (node (lf 999887088542466190) (lf 95661135872028) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1135011022429913260) (lf 9298194940028278063156) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123710025179345) (lf 8560009903114404757516) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522871) (lf 6493992592248802672672) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1187975) (lf 3424627) (lf 6936768496512700645414) (lf 1187975)) (node (lf 3959791659) (lf 8486285994806401679404) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 1135009369001230394) (lf 15638012103) (lf 15638012103)) (node (lf 892973) (lf 7969741115451901263886) (lf 892973) (lf 892973))) (node (node (lf 14026940557) (lf 837765197128482862) (lf 990910677626060856) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 8486511174787770613804) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785989) (lf 9371954912317672259668) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800663) (lf 999895884231999508) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 14630821978) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279136281) (lf 1144009971320422446) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622509721) (lf 7010402336126691033100) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195149) (lf 7674728322658879438870) (lf 3195149) (lf 3195149))) (node (node (lf 1843361) (lf 1144013269854748700) (lf 1843361) (lf 1843361)) (node (lf 12819325103) (lf 126450682921014) (lf 12819325103) (lf 12819325103)) (node (lf 811075) (lf 999895883695128588) (lf 811075) (lf 811075)) (node (lf 3277119) (lf 6789194540624220913696) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 999902482107170848) (lf 286731)) (node (lf 11611218085) (lf 1144016568389681180) (lf 11611218085) (lf 11611218085)) (node (lf 4765294659) (lf 1135024762163740726) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 8560172032700990390284) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10403029131) (lf 3408255) (lf 990910676418101286) (lf 10403029131)) (node (lf 33538393350157) (lf 981879282806997036) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124496039062568972) (lf 1135026961187029068) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657385143260479536) (lf 8560226076996030562318) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46731190542357) (lf 1135006071204577332) (lf 7674737351848366751806) (lf 46731190542357)) (node (lf 12148170899) (lf 963865983540707374) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 9371954915616207143002) (lf 48934106587207) (lf 48934106587207)) (node (lf 2089211) (lf 990906277163565076) (lf 2089211) (lf 2089211))) (node (node (lf 33537051025421) (lf 1008923970718318599) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911211163) (lf 981883680853688372) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 6493929530858903093260) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 7010510430214329516058) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3539291) (lf 999913477223612448) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1135023662652096540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954873085387358340) (lf 12482871354) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257865) (lf 7674512145478718750734) (lf 15638257865) (lf 15638257865))) (node (node (lf 79174300680324) (lf 138546786828293) (lf 7674701315354766327856) (lf 79174300680324)) (node (lf 130304812884133) (lf 981879282807177260) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107603027) (lf 123159664394326) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 990876590349172756) (lf 2007251) (lf 2007251))) (node (node (lf 10256777044238889312262) (lf 139646903238710) (lf 990910679236673616) (lf 10256777044238889312262)) (node (lf 103915996995749) (lf 116559910174766) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211661586583) (lf 120956211978260) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 7010483406417541988374) (lf 2089087) (lf 2089087))) (node (node (lf 14966841505) (lf 1144052852877934716) (lf 14966841505) (lf 14966841505)) (node (lf 68723570745373) (lf 954862085102796852) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967070935) (lf 999883789067042828) (lf 14967070935) (lf 14967070935)) (node (lf 3457327) (lf 990895282449776666) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1237127) (lf 3457387) (lf 990893084097576996) (lf 1237127)) (node (lf 11879653543) (lf 126451891093532) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 954865383637680186) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 6936696425724523053070) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 954857687928700972) (lf 7674692312553558081592) (lf 2214731789)) (node (lf 91277957943850287122169870) (lf 9371900847131911159852) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8043744303020015894674) (lf 139653412798566) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072821) (lf 7010501419716539875348) (lf 2072821) (lf 2072821))) (node (node (lf 5972959257) (lf 117656670355532) (lf 5972959257) (lf 5972959257)) (node (lf 31339772796951) (lf 9371909855430677545006) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769429) (lf 120958896332860) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 990888685111476246) (lf 3260675) (lf 3260675))) (node (node (lf 999903581216882830) (lf 95665565057052) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 69823216705583) (lf 9372080995515052818484) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709890961617) (lf 990882087370522636) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277113) (lf 7674584212968361459744) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187973) (lf 3408249) (lf 8560081975002093977638) (lf 1187973)) (node (lf 3154468875) (lf 810742494550982700) (lf 3154468875) (lf 3154468875)) (node (lf 14564335817) (lf 14362001484) (lf 14564335817) (lf 14564335817)) (node (lf 2072813) (lf 7674638246268285353998) (lf 2072813) (lf 2072813))) (node (node (lf 1204243) (lf 954858787440328750) (lf 7674701321951836094524) (lf 1204243)) (node (lf 3288719401) (lf 1135001672419835948) (lf 3288719401) (lf 3288719401)) (node (lf 134705007239381) (lf 9372081013107238862932) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986667575) (lf 7969822183543728963604) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 1089656) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308765289750265880) (lf 12080037940) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 977398781112287384) (lf 5534689831825006821388) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162383) (lf 990906277297782806) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 116553870131228) (lf 11208532131) (lf 11208532131)) (node (lf 1564861) (lf 14227767350) (lf 1564861) (lf 1564861)) (node (lf 15906709669) (lf 7674674273965792755724) (lf 15906709669) (lf 15906709669)) (node (lf 3424579) (lf 7969786161343779700768) (lf 3424579) (lf 3424579))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 990896382364074016) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8053686300) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 119854821228598) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 7969930265536739541004) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3539327) (lf 7674674293757002055728) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 1135001672419295276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223437) (lf 1144040757645852748) (lf 6510223437) (lf 6510223437)) (node (lf 958563) (lf 6789077440436839301140) (lf 958563) (lf 958563))) (node (node (lf 83418980840614172431630340) (lf 8926101558) (lf 990910678028714046) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 95665565122606) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788950) (lf 1135026961187274842) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436586065756268) (lf 122060555845652) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 33537050976269) (lf 1008926172224684122) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224218816401005428890) (lf 1135006070465986612) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103322218715) (lf 7969669056758351577100) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195173) (lf 7010555466210603302938) (lf 3195173) (lf 3195173)))) (node (node (node (lf 303109) (lf 3440993) (lf 8560262115688654241824) (lf 303109)) (node (lf 1384489) (lf 1035945568885194780) (lf 1384489) (lf 1384489)) (node (lf 12027736542807803314182) (lf 1135009369000869946) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 893027) (lf 6124994650483552600078) (lf 893027) (lf 893027))) (node (node (lf 9961448974183116652550) (lf 139646432673797) (lf 7969876242132420296752) (lf 9961448974183116652550)) (node (lf 8707709976289488486564) (lf 1144008871808434220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151171) (lf 139652339056726) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 6125039689778361270292) (lf 2023603) (lf 2023603))) (node (node (lf 14429659287) (lf 12483338298) (lf 1044956073788506192) (lf 14429659287)) (node (lf 101716973625493) (lf 126455514972206) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 120957017284640) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884832075838) (lf 990879889018322966) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12819062927) (lf 94563100622876) (lf 12819062927) (lf 12819062927)) (node (lf 16980091067) (lf 9371909858729212428340) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 6789122472035066576908) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 999903581216161818) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335877) (lf 3408241) (lf 7674701308757696561188) (lf 335877)) (node (lf 12416524453) (lf 139646433427484) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 9298122885732774887482) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 7969714093854136991758) (lf 1958059) (lf 1958059))) (node (node (lf 5436088337) (lf 94566926450732) (lf 8560136028093227171896) (lf 5436088337)) (node (lf 97318524477583) (lf 963864886311043116) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308436063486623812) (lf 8486466160781729382484) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007221) (lf 6936723450620822208532) (lf 2007221) (lf 2007221))) (node (node (lf 12416393367) (lf 139646903238732) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 9298140893534214635566) (lf 34638307581975) (lf 34638307581975)) (node (lf 103971162662587912732344344) (lf 972891875365814352) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3547567) (lf 990893083158052886) (lf 3547567) (lf 3547567))) (node (node (lf 1297054836503805968) (lf 98961147199516) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1432213954964701230) (lf 1008908577555300406) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123709890896033) (lf 7010510422517748121612) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440955) (lf 6494001599448057430048) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253521) (lf 3539321) (lf 8560118003799113007142) (lf 1253521)) (node (lf 11611234467) (lf 7822230229749414133804) (lf 11611234467) (lf 11611234467)) (node (lf 5167996995) (lf 983116) (lf 5167996995) (lf 5167996995)) (node (lf 909415) (lf 7674674275065304383502) (lf 909415) (lf 909415))) (node (node (lf 10134659219) (lf 95666438078510) (lf 7674728343549600366652) (lf 10134659219)) (node (lf 11879702701) (lf 6862999539014284247086) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771093) (lf 9371927891819419615318) (lf 134704738771093) (lf 134704738771093)) (node (lf 139654554501334) (lf 7010609506107596963860) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 14698111123) (lf 17046683653) (lf 14698111123) (lf 14698111123)) (node (lf 101716906541208) (lf 98964100005940) (lf 101716906541208) (lf 101716906541208)) (node (lf 1558312547387064394) (lf 6124985642184786214924) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3195157) (lf 1044957169407819798) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 126450682740764) (lf 12013854883) (lf 12013854883)) (node (lf 1564849) (lf 15435874358) (lf 1564849) (lf 1564849)) (node (lf 134156258181316) (lf 7231970430594467725324) (lf 134156258181316) (lf 134156258181316)) (node (lf 3342661) (lf 6936804522011184791584) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 7969876233336327274528) (lf 1138823)) (node (lf 56628540137507) (lf 14362001436) (lf 56628540137507) (lf 56628540137507)) (node (lf 1613893) (lf 1135030259721961526) (lf 1613893) (lf 1613893)) (node (lf 1108013067185733798) (lf 122060555780108) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7453250302387237781643) (lf 8925921308) (lf 7010609521500759752752) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 7822257251347178405932) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15034097864) (lf 117661971955796) (lf 15034097864) (lf 15034097864)) (node (lf 974931) (lf 8559964871516177481748) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 1105974) (lf 1044957172092174398) (lf 810731505810817156)) (node (lf 31339638464533) (lf 8264979110216524578862) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 1144037459111116896) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347516) (lf 6936669408524805292054) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805797015) (lf 1144034161180262490) (lf 10805797015) (lf 10805797015)) (node (lf 33539064504349) (lf 119858847760436) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553499295962) (lf 6125012663782550487052) (lf 138553499295962) (lf 138553499295962)) (node (lf 3162407) (lf 6936804518712649908250) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3359079) (lf 6789194542823244169252) (lf 1351813)) (node (lf 7046766631) (lf 1008926169741606940) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 119859250413626) (lf 127008023060679) (lf 127008023060679)) (node (lf 909387) (lf 6125012664882062114830) (lf 909387) (lf 909387))) (node (node (lf 96216999387275) (lf 810742499852582956) (lf 7969930285327948841008) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 126455380754476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 138553095848026) (lf 14698586323) (lf 14698586323)) (node (lf 1126035163149123762) (lf 7010483405318030360596) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 1677910037) (lf 981886982408585274) (lf 127558248792168) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 7896161322331974303790) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 936845486160740400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114718399) (lf 6936723451720333836310) (lf 17114718399) (lf 17114718399))) (node (node (lf 14966513807) (lf 1035922479140667420) (lf 14966513807) (lf 14966513807)) (node (lf 12685058221) (lf 9298140896832749518900) (lf 12685058221) (lf 12685058221)) (node (lf 193520556703776) (lf 7674566187574735667212) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391797) (lf 8560226083593100328986) (lf 3391797) (lf 3391797)))) (node (node (node (lf 335897) (lf 3506545) (lf 990906278237306916) (lf 335897)) (node (lf 15637881001) (lf 783720898263105580) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 9298140900131284402234) (lf 7047159881) (lf 7047159881)) (node (lf 1126030764565676202) (lf 6494001589552452780046) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 11879456911) (lf 1144008872412823596) (lf 7969876246530466807864) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 8486484153190006341676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308436063486509076) (lf 981901275053113428) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147495) (lf 6936768486617095995412) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 14362001413) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 9371954891426951331886) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 5903597691702104670220) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227913) (lf 990895282181341206) (lf 3227913) (lf 3227913))) (node (node (lf 1297089471455625232) (lf 981883680853491740) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325179) (lf 622646) (lf 17114325179) (lf 17114325179)) (node (lf 15101272225) (lf 7010555458514021908492) (lf 15101272225) (lf 15101272225)) (node (lf 3277117) (lf 7674593220167616217120) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1646745) (lf 3391869) (lf 990895283255083046) (lf 1646745)) (node (lf 12550791339) (lf 810742498980167724) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 1144030862041055308) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 990895281644470286) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 98964972601396) (lf 999913479102660668) (lf 10403111059)) (node (lf 11879686289) (lf 8264952088618760306734) (lf 11879686289) (lf 11879686289)) (node (lf 134704470204565) (lf 1035945570093285462) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164280) (lf 990895282047123476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 120409073868947) (lf 1008922871206674437) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665754) (lf 7822257255745224917044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610379350227) (lf 7010429357724455305228) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162391) (lf 6936696432321592819738) (lf 3162391) (lf 3162391))) (node (node (lf 88253503491431971867082756) (lf 102259682131996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548465) (lf 963886874261880886) (lf 1548465) (lf 1548465)) (node (lf 134156257886372) (lf 999902480764993548) (lf 134156257886372) (lf 134156257886372)) (node (lf 3260743) (lf 990893083829141536) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90119) (lf 3440973) (lf 7674692299359418548256) (lf 90119)) (node (lf 11611185315) (lf 1008908577555300380) (lf 11611185315) (lf 11611185315)) (node (lf 1450145) (lf 1008923970718318646) (lf 1450145) (lf 1450145)) (node (lf 108203214782563297027211302) (lf 8560145011103226118156) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812045835) (lf 3539325) (lf 999903582021468198) (lf 1812045835)) (node (lf 1417261) (lf 11543167020) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 1008926169741606988) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139654017630382) (lf 990900779202691086) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7748434236364146507923) (lf 1008905279020367877) (lf 1044956072446328892) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 95662612332590) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 9372081014206750490710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007707) (lf 999903580813508628) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477275) (lf 981902372551442437) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399648939) (lf 9371783757939645825076) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245066907) (lf 8559955859918876213260) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 999887088541499418) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3440987) (lf 8560181050895361425440) (lf 1597579)) (node (lf 127004935774371) (lf 16912449564) (lf 127004935774371) (lf 127004935774371)) (node (lf 13490495683) (lf 138546787582006) (lf 13490495683) (lf 13490495683)) (node (lf 7047274537) (lf 6789068429939049660430) (lf 7047274537) (lf 7047274537))) (node (node (lf 80999653353768227677749252) (lf 116553869918215) (lf 990895283926171696) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 9371783753541599313964) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329702032) (lf 138552693194836) (lf 123159329702032) (lf 123159329702032)) (node (lf 111830139851395718072385586) (lf 6936669407425293664276) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256632912558071889926) (lf 138547391594550) (lf 8560226106682844512324) (lf 10256632912558071889926)) (node (lf 93091568025196665124454420) (lf 981880382318805038) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415255) (lf 1144052852273938552) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980353213) (lf 6493974572352735019030) (lf 16980353213) (lf 16980353213))) (node (node (lf 12819112087) (lf 139646903238776) (lf 12819112087) (lf 12819112087)) (node (lf 33538661785629) (lf 139650057355316) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101321431) (lf 7674539165976971395084) (lf 15101321431) (lf 15101321431)) (node (lf 3440941) (lf 7010609509406131847194) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3359083) (lf 8560081973902582349860) (lf 319495)) (node (lf 7046832169) (lf 1035951066443415580) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575462789254) (lf 139650460008506) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 109412288176133264657432618) (lf 6125039686479826386958) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 94566926090284) (lf 122060556075056) (lf 2214731791)) (node (lf 34637770743847) (lf 8486457131592242069548) (lf 34637770743847) (lf 34637770743847)) (node (lf 14430134419) (lf 139653010145376) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 8560009907512451268628) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410069) (lf 1089612) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424645268) (lf 8486466139891008454702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426882133) (lf 936852083230507068) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072801) (lf 8560036930209727168534) (lf 2072801) (lf 2072801))) (node (node (lf 999903581619568790) (lf 11677319196) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1564735) (lf 9371981916323250487348) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 6789140486433576091660) (lf 15101321433) (lf 15101321433)) (node (lf 3178809) (lf 6789140497428692369440) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253511) (lf 3539315) (lf 7674638259462424887334) (lf 1253511)) (node (lf 3020251147) (lf 783720901215895596) (lf 3020251147) (lf 3020251147)) (node (lf 14027399365) (lf 1144016568390189114) (lf 14027399365) (lf 14027399365)) (node (lf 8389501005) (lf 990883187016384526) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027071633) (lf 95666437718062) (lf 122060556140600) (lf 14027071633)) (node (lf 8781505959233624260750) (lf 9298167914032467279916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785941) (lf 9298194957620464107604) (lf 121510330785941) (lf 121510330785941)) (node (lf 8523800631) (lf 6936804515414115024916) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 15033475168) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 9372080992216517935150) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008925627905638600) (lf 7674485122781442850828) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3244301) (lf 7969876227838769135638) (lf 3244301) (lf 3244301))) (node (node (lf 15100813457) (lf 102258474139676) (lf 15100813457) (lf 15100813457)) (node (lf 140200551866543) (lf 8053686326) (lf 140200551866543) (lf 140200551866543)) (node (lf 811043) (lf 6936804511016068513804) (lf 811043) (lf 811043)) (node (lf 3309887) (lf 6936768493214165762080) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 8560136014899087638560) (lf 548875)) (node (lf 12148088997) (lf 622620) (lf 12148088997) (lf 12148088997)) (node (lf 97322144410151951708749891) (lf 1144031961552699446) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805324288199) (lf 7674737324360576057356) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476770955) (lf 3441023) (lf 122060555993126) (lf 11476770955)) (node (lf 33538124849165) (lf 1008900880973873196) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531337228) (lf 1144034160575987788) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1657385143260282928) (lf 990910674807488526) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 46732801187861) (lf 1144013270325116980) (lf 990906279982137406) (lf 46732801187861)) (node (lf 12550824099) (lf 981880382318624814) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 1035947769116541018) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056411) (lf 999913476418306068) (lf 2056411) (lf 2056411))) (node (node (lf 18143888187405) (lf 117656670634070) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 1008905279020564532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224362949183415074970) (lf 6789077436038792790028) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 7674593216869081333786) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 8560226086891635212320) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1144030862041055260) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 981886979388571706) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 7969660050658608447502) (lf 15638257833) (lf 15638257833))) (node (node (lf 94567463469188) (lf 138547391594524) (lf 990896383437815856) (lf 94567463469188)) (node (lf 130303739076749) (lf 1008900880974053420) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 126458199326806) (lf 5704933443) (lf 5704933443)) (node (lf 2007219) (lf 999883789603913748) (lf 2007219) (lf 2007219))) (node (node (lf 10256777044238822162438) (lf 139646432886791) (lf 999917878491414608) (lf 10256777044238822162438)) (node (lf 103915996995733) (lf 117659421818926) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068487) (lf 792721501991600160) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884832141422) (lf 7231844335302459260950) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10403111055) (lf 810742494416699420) (lf 10403111055) (lf 10403111055)) (node (lf 11658900734476825231388) (lf 9298113875234985246772) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 17114587355) (lf 8559982881516640485388) (lf 17114587355) (lf 17114587355)) (node (lf 3522863) (lf 999902481704517658) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1368199) (lf 3539307) (lf 8560118002699601379364) (lf 1368199)) (node (lf 12416524455) (lf 1135033558256893980) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 9371900854828492554298) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 7010483402019495477262) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 1008900880973791237) (lf 7969840217733447778360) (lf 3288473613)) (node (lf 91277957943850287122137102) (lf 8043744281021662281772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 16912449656) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 7231862348601457147924) (lf 16980549845) (lf 16980549845))) (node (node (lf 5973155865) (lf 119855693643852) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930791) (lf 8265123225404600696878) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426865737) (lf 972881979761164350) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 999895884366217238) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 1135002771930857500) (lf 1318945) (lf 1318945)) (node (lf 69823216672815) (lf 102259682132022) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305049) (lf 999889286625263628) (lf 15101305049) (lf 15101305049)) (node (lf 3309881) (lf 990882088712699936) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253509) (lf 3424633) (lf 6936804525309719674918) (lf 1253509)) (node (lf 3959775267) (lf 6862999537914772619308) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 14630469708) (lf 15638077641) (lf 15638077641)) (node (lf 1941677) (lf 990888684574605326) (lf 1941677) (lf 1941677))) (node (node (lf 1543675923) (lf 963865986695086126) (lf 7969849227131725791292) (lf 1543675923)) (node (lf 3288719377) (lf 1144008871808794668) (lf 3288719377) (lf 3288719377)) (node (lf 121510599237781) (lf 8265123247394833252438) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783975) (lf 990893083023835156) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738707987) (lf 1106040) (lf 50031738707987) (lf 50031738707987)) (node (lf 11511308765289616048152) (lf 954862082686631988) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 5682263784414951669772) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244303) (lf 999913476552523798) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 117653515976732) (lf 11476967587) (lf 11476967587)) (node (lf 12819308721) (lf 14362001462) (lf 12819308721) (lf 12819308721)) (node (lf 16443580613) (lf 7969822179145682452492) (lf 16443580613) (lf 16443580613)) (node (lf 3178821) (lf 990888685782564896) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 8560145022098342395936) (lf 1138821)) (node (lf 30239724216359) (lf 138546787221532) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624729795) (lf 1135026961187029046) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 990906276626694156) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624270987) (lf 9060139013) (lf 990893084902883376) (lf 13624270987)) (node (lf 90673421184014633310388236) (lf 1144008871808253996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436448785) (lf 138546787582028) (lf 5436448785) (lf 5436448785)) (node (lf 958547) (lf 6936651393026784149524) (lf 958547) (lf 958547))) (node (node (lf 83418980840616371656237060) (lf 5100716039) (lf 999917877283455038) (lf 83418980840616371656237060)) (node (lf 33538930286629) (lf 1135002771930923054) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511405016791359471638) (lf 1144034160576233562) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14020088513050675347516) (lf 1044956069761974292) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020867438799962132) (lf 1008926172358901850) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9224227823600260169882) (lf 1144013269854945332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766869) (lf 990874390789013516) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227941) (lf 7674638252865355120666) (lf 3227941) (lf 3227941)))) (node (node (node (lf 565253) (lf 3473761) (lf 122060555943968) (lf 565253)) (node (lf 2751782949) (lf 117655797940252) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 1144016568389828666) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 6936651389728249266190) (lf 893003) (lf 893003))) (node (node (lf 1215980696489771014) (lf 139646903238684) (lf 990899681972748336) (lf 1215980696489771014)) (node (lf 8707655931444491223180) (lf 117659287601196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586627) (lf 123159932829786) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 6493974571253223391252) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 12483354682) (lf 122060556402776) (lf 14429642899)) (node (lf 134702591025317) (lf 11677925422) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 138003474546720) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783983) (lf 8560009908611962896406) (lf 17114783983) (lf 17114783983))) (node (node (lf 14966546575) (lf 11543085084) (lf 14966546575) (lf 14966546575)) (node (lf 103916399665325) (lf 8265123228703135580212) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332287299617) (lf 6936696424625011425292) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260721) (lf 7969930273233320935450) (lf 3260721) (lf 3260721)))) (node (node (node (lf 204817) (lf 3441009) (lf 990896382632509476) (lf 204817)) (node (lf 15637749925) (lf 1144052852273938460) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 9371909862027747311674) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 990879888481452046) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 94567060668460) (lf 7674701319752812838968) (lf 5436219409)) (node (lf 131403519221903) (lf 9298122878036193493036) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544182333624451366932) (lf 963886876543598676) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443416757) (lf 7010510426915794632724) (lf 16443416757) (lf 16443416757))) (node (node (lf 14563877015) (lf 139647037456460) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 9371927869829187059758) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048106303450790821912) (lf 120960238510160) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3383707) (lf 7010609507207108591638) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164750401552) (lf 12080021532) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1432213954964668462) (lf 102262634922038) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 15101304993) (lf 7969741114352389636108) (lf 15101304993) (lf 15101304993)) (node (lf 3473723) (lf 6789149504627947126816) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384593) (lf 3187075) (lf 7010609516003201613862) (lf 1384593)) (node (lf 12550774955) (lf 7896017206044386557996) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 16912449612) (lf 6107537483) (lf 6107537483)) (node (lf 1040495) (lf 7010609502809062080526) (lf 1040495) (lf 1040495))) (node (node (lf 10403094675) (lf 1135002772669693998) (lf 7674737350748855124028) (lf 10403094675)) (node (lf 11879702697) (lf 810743595539005486) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206597) (lf 8486511197877514797142) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077785) (lf 7231970434992514236436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627467) (lf 17046741118) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 1135006070465806388) (lf 1531963) (lf 1531963)) (node (lf 1558312547387064346) (lf 6493920523659648335884) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3277077) (lf 6125039693076896153626) (lf 3277077) (lf 3277077))) (node (node (lf 12013887651) (lf 8053506076) (lf 12013887651) (lf 12013887651)) (node (lf 1564833) (lf 983094) (lf 1564833) (lf 1564833)) (node (lf 134156258181284) (lf 7674692288364302270476) (lf 134156258181284) (lf 134156258181284)) (node (lf 3162439) (lf 7010591498306157215776) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 8560172043696106668064) (lf 1204359)) (node (lf 56628540203047) (lf 14630469660) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 1144037459110920246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720617126) (lf 1044956069225103372) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 102258473926661) (lf 7231970450385677025328) (lf 1155085)) (node (lf 97318390292645) (lf 8043618180232095678508) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329702032) (lf 119860995244116) (lf 123159329702032) (lf 123159329702032)) (node (lf 974899) (lf 5903651739295679725588) (lf 974899) (lf 974899))) (node (node (lf 954846693886673028) (lf 116557158711350) (lf 7674737355146901635140) (lf 954846693886673028)) (node (lf 33538661720085) (lf 837765196256067630) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 9372081019704308629600) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549853) (lf 7010456384819777716246) (lf 16980549853) (lf 16980549853))) (node (node (lf 10805797007) (lf 1144037459715145824) (lf 10805797007) (lf 10805797007)) (node (lf 68723570860085) (lf 123157382692916) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553297944788) (lf 6493947545257412608012) (lf 138553297944788) (lf 138553297944788)) (node (lf 3227943) (lf 7010591495007622332442) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1613957) (lf 3408231) (lf 6936768495413189017636) (lf 1613957)) (node (lf 3288670245) (lf 1035947767908483100) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044291) (lf 123157785346106) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 6789095451536813932558) (lf 909355) (lf 909355))) (node (node (lf 11745222795) (lf 94566925910060) (lf 990906279042613296) (lf 11745222795)) (node (lf 1433647) (lf 11543707692) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 139652607492186) (lf 14295916739) (lf 14295916739)) (node (lf 2007157) (lf 7674566191972782178324) (lf 2007157) (lf 2007157))) (node (node (lf 2214797335) (lf 102263507845178) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 9298113871936450363438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 138003474677808) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114587327) (lf 7305658333195195957270) (lf 17114587327) (lf 17114587327))) (node (node (lf 14966841495) (lf 94566053412892) (lf 14966841495) (lf 14966841495)) (node (lf 16980091061) (lf 8486511179185817124916) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401054597152) (lf 7969714092754625363980) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424565) (lf 990910675612794906) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598041) (lf 3539313) (lf 999913477492047908) (lf 598041)) (node (lf 1400875) (lf 7895990184446622285868) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 9371927876426256826426) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 6789149494732342476814) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 810743599364210734) (lf 990899682509619256) (lf 14026940559)) (node (lf 8781505959783715651750) (lf 981879284820557868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237843) (lf 9298140914424935563348) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147479) (lf 7010555462912068419604) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458905) (lf 14362386518) (lf 12416458905) (lf 12416458905)) (node (lf 31339772813353) (lf 9298194936729743179822) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441764553) (lf 6124958620587021942796) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260681) (lf 999902481436082198) (lf 3260681) (lf 3260681))) (node (node (lf 10625756950164750401552) (lf 1008905279020367900) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1564847) (lf 117653516156982) (lf 1564847) (lf 1564847)) (node (lf 15101206689) (lf 7231916387398939181068) (lf 15101206689) (lf 15101206689)) (node (lf 3309885) (lf 7969741125347505913888) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1646761) (lf 3416479) (lf 999902482509824038) (lf 1646761)) (node (lf 11745452171) (lf 9297969755648862617644) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 1008923970718318668) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 999902480899211278) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 98965106819124) (lf 8560226102284798001212) (lf 12013723795)) (node (lf 797232803100295312) (lf 810743598491795502) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9003002018649834406084) (lf 9298194958719975735382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872496543863466033208) (lf 999902481301864468) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 120409073868939) (lf 1008922871206674439) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550600218) (lf 8043618184630142189620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350219) (lf 7231790286609372577804) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211543) (lf 7010483408616565243930) (lf 3211543) (lf 3211543))) (node (node (lf 10773096719422698307588) (lf 12482723868) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1548449) (lf 1008922871206674486) (lf 1548449) (lf 1548449)) (node (lf 1892455) (lf 8560136003903971360780) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 8560118000500578123808) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p34783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ad2784c4b30aed1a7e38b91c50d3d381e7848e07031e405a7bed26f1b6e06247be526f8306063c6d15189a3121f42936c3130d7949ae384826b07920dea934c7ad0fad499e33d86028ebb21a43ae8062a4cb147429281caa4c707749288558903320643bec8770ef9218e43f88630d4d49860eb924fa49e1e0292fc81b0eeb21e43ba525d8f1e077a92dc7b9105e1dc292cc0ef0251495e1e78b20a48f2f649238c2aa4ab1b8c3758c2a8f8721c43e1486590e2219435347bd90fe1ef240ec8691039494e3c5876d90ee1db2928c81d249f21a43c7524d90861f5a925c3c918551d9643c8764a4930f2c923c3cd162d1e5e07380808ebf107426a471580c61d7c40f40b5808600c404280c5016a08043b788690f2d14268a486c70c6e1c52280c5010d5a1422922c419082213fa921c7db0fd620b28b7c70907961cca411d16f104520564388814a28312f48a0520b8cee1b9490551858e1205b48c252418fd61f6a8edc2f505bd222617a82e29087216c42147318e120f2c8ed469f91121f4438287310d3e0dea91fc8330b7548f68ba887aa4770c1c384864d0c9619248a5837b02ce0f1c2c886b30e8148e643f8832a46f1b8c33d872ea46b3c140c89014a46711ac0405231896615d2917c791245b1d7c03147cb90d21f2a915c2570c611f3e41787cea45312cc28a52238aba488a3abc7570f45489e33b8838904b209439752038cee1cba426c84d0c8d477638886bb061e0c449018590975b1b1c5d647518ea221f2412c707111222343ab875110f620948ee86370e3547be38384770cce47ba912c71104fa0f641c951cf84fa19728b6c71104fa0f9c34287410d6a0e5a41cc7071072473c8b65223897614ea910c71104fa0f9c342838f0d6a1d0290ec5430a05473e411872f0eae1a4c8e751fd9116208a8b6c7070af215dc31e91fc82ff1c440bf847f22da487290fc74317951cd63828734a43b1c44141817f0729459638891648e671b9c39948398e06222444687570ea221ec412921c8ea71d4c41c521d8af215dc31b86970e29486e33b86e70e5d48663968748a42f1b3c28152158a8a14522b5c35d05d210222b3c56700fa15aa260c4bf098200ba909c71107d21d0229fc71102f647ea29cc53f0d6614e2908c67f0e0a1b9c1e78730a41f1c14371867b0e61181e2f18606a41b094412585f6a417453c39748478eae211c323471d8e3a191c43d888b108d20ae3a9882aa41321fc412520788fe480a902c09b02fa480e23e802e8947128c4125201877619c415a51ff9082223a8fec69d0e5d47ee26185ad0b2147e6372872ea3ef220c404c85b101147d634691f390fa21fc42a51f1a28e214a8f7c88d0ea22094444875710f61c5434b8574a3db19dc8f5c7050e6147a6366866d0bed479e0fa8232a3cb09f4171519d8cde46723d7d1c511111d563aa87ae908321c442051e384c20bac16551e18caa19441da838e9093212432351df8c8e20a442d884ca3bb1c1c2ba86970e31476e183837aa3b309ac1838382a3af19848eac7030e29474e32491cc8e5f1c1439751d18bee45542fe51cf90f61c528e6c6cd0bed472e2ba848b2393208c4458802a38f208c8e2c88b10f51eb642d87aca38708ac341822ea383013c115868307f11d7e428875e868f1044221433d867a1abc1a351bf828a03c408881d9237b1dd443c878ca377130c2c551b9819a07528dbc0fb01f21af28dac309071d46ce23084a0a3631ad435d8536a357146428f86bca04746ac811844d205146be8d78fe504923fca8d7c245048e3ffa8d6d1ad206a116c81451ad88ba116481751ab889e116481051a98c2a19728d3c1ed0426469636a8340a34301448d0519f849a092c15a501fa33e407c229902ea0334064226844b2035406681084532031468e8d190270896407a8d1c45108ae40628d0c4170881467e22d84572035467638882770cb9466e027824f0101466607b811ca32f09141b5519581ee056c08e45298a5e14a435e519388c212928c8c05108ca02028c7c70d0dde1af28c6c2ab0155462e07b8335023902ae01c80aa8f2b21e43ca4401809e462a1fcc24b23190fc61f8840107f242728c6c04f03da08ba8c5c22f00360202007c04f049a08c2000c00f000e000403184330eb21fde43b87f6a3131d5c43d871ca30f1c0c3e887d90eae1d4c43d882b0aee15e434b86370e3946161c086a50af5460e2378080a303460438e887b0eae1f44430837b0c861a9a8c0c6350c721a9c1bd886510e21f528bfc17b22fb0f6c8b5517b80ea15a28bcc17502f200ba8bbc4c30e1e164423e8442a2eb222c3e851738e0a0c1c373838322ba1cc28b8d1610b7145be445883089471d44446449d893a01e4251516d8d7616428a1d1430b2145ae388827707660e4a3e9c7050fa61f643a88753111a20ac397863d0af145663359158a2d319c41e082b8a2cf0c241a2516587220e4c357864f0e55458e3c088690edd45868a38830a2bf1b2433483a90e2d4576446915b90fe1f4a8acc0a50535455e182837aa2ab11ac31843ef856a0fbc19f51538e0a208c41287570ea221ec44687150c661cba8a8c7050cfe0984398914f8c8e2234424c87f1091453636086670e2d452e1838380a2931c1c2568574a28f222c44451458d9e1caa8a1c4c9099600ba8a0c5970b1144fe135826514cd) (ReplayFast.packedGroup 6 0xe940b69186a68b1bcc35e53438daa17d29a0c6410ae94cfe34292fca67b19a48ea532787b24c9a99dc6c123a94ad636492b487df08441f7838ea673151c26a53378cd20eb414a5335842217da999d1ff0fa14cc62f186eb10c94cbe1848390a65b19142bc532b85060e4a994c6210c354c9e13e92d8a64b0eac991c6c90e314c863b1887aa63f1a84417522fa45e075298ec75d0edd4c6e03f931980f615c298bc4110a094c56180838ea42b12ac90a53138d824a32988c5e70e954c3e32d82b8a61b0c1c1be5187a30e0df2985c24f04614c2631085f6871b0e3432e53078da6140a982c075094d4c0e1848340a6031bc43a052ff855a197297ec3e10e814bee3ba8758a5f3084497bc66f0bf94bd603a8570a5e70f7497152f18c6e4752284c6db0a114bbe132837ea5db1b942a291ed22c216ea975c277071d4ba618486bca5cf20ac44991eca5cb1b6c3609152a5c709dc96c52e185020a0c26052df811e02aa96ec4ad0a110666442878903314b661d891b4882b105421652cf87b24a7a8a9d1530aea18dc31e92ce8a131b1c28491530aea223496c52dba28e15d496cc63d0e5d4b5e2178512a5ab009418952d38c4210bc30c52d1905615da967c72f259b22343a891d4a587186430e86490d064834961822aa59712f427f52c98f5e1c5a963c6830c314b160f88212a58707b42fb52c18822110295fc717247a0df295ec6810dde118c2388618a57712ec27f40bd84fe02f417152b984a208aa95bd2090ae94ad61d58716a5671b1c94652b1883e1fa403152af8ffa21aa956c86311194a463369290a5571d4443652a98056110a953c25d0c6148fe2a28509247d4a9617182e504f608ba951c7b90eb54a860ad811ca53f09f41c7529da36e047294dc211067d4a6633487168a1348243a88508a52f04ac94ac77d0e994a4e36985f4a5231b342fa42f985f20bdc040528f897a1622411c8230b754a3633391d4a4b309ac92c528b8d8249be333920b24cf471c8ea5259874a1c5c918d23d06fd482e25991e388ee15d28ecc2fd05f602028e5c6c30a9a1bea8dfc5a3234f130c2c4518b8a921bea8c2c26b070546062fa85f90d561b54129865d053e084a8bbc25b0c6120fe424883ea2e71d2c3a651578a8e1bea8a5c4772291450e382920a9e131c1c8e5488b8e06460243fc47723091426381850890f3060c8df48778e1e450a438c03d234d21be028917690d30f2c8b94867832249ba430c70922ad216e022925890b3178c93348518e0a3c22427c7072461213633c91e290970f248ec47338e0a1cca41ec15b23150dfe384837e822300cc08846038bc6180a0ffc03503fd080601a820083fb00d40fe4421806e108220fc037083d108e01b8422814f00c405340a9806202a2095c045025504a60228128825f0114097412d808a04b2093c045024d045601981148173010c05c40b7808602da05dc0430175088e02382228443011c11041178066045a212c0370849044e019811290771c248a54435809210d221bc049086d10ce02484328873012421c46058bc618123d2c87f0f49201643f8804901f21fc407476391161d8a3fec88b1079005642880148fe721443f947a190a21e823ccc8510f311da642887688f6f21443db47fb90a21ff23cfc8690f3d1e0643487808fd721a43fd47c58fd61f123e0c7eb0f811eae3f587aa902f20ec40b480b9076202a3c4c83b0f1120be42d884c9043216c42c440f90e2103a408c87110dd1efe43887be8feb21c440847e98fd21fd2400c7e910411fc63f488008fcf20bc3f347df905e1f7a3dcc82f0f711e6e417879a8fdb21e43f8474b90ee1d2a3f0c8770fc11e7643b879c8d4f219c353476390c21a9a323c84f0c8d1d864258646881f1fb420740638ec6018a3adc76100c51d663ad80628e9b1d6403140158e9a00523a7c74f00291f6e3ed87eb112a47aa1bdc70906f50e0e384838286fb1c241be43818e120e0238dc7030e354536381914c8af31c1c2bc45758e0e15d22bbc7070aed15ee383857aa4ff014493f51e7809e479a8e0c24b2381470e02791c2a28b1c2c8a2434780a20d1a900c277240147ee38791faa3771c3c8dd51b58e2246d28cac03b2329466601d9198a31b02348c6422b809e08aa116c04f045908be027822e8467013c119444580a21112221c051088511060288440888f014422347418e1a1d02118c04f04611636387858c8b171c3c2c543978e220e5a2c8c70f0b21162638785888b1f1c3c2c751418e1e4502057c039015d02b601c80ac824300ec090411f8076047a08ec03b0239030602580c08273013409c40b1807202c2091c03b0245084e01e8212885b00fc216438f8e220e3a1c8c71107210e4e3888392872b1c441ca515f8e06457a395c70b0e5549f6381927ca4f71c0c93d474b8e960052944c0970cb94a1e6c58e9103123c6a942c28305021af4941c4c5098e00ba940d06521260d4c7a4527f882e110a93ec7070e12317293dc7070e0a346293cc0510a7149de25d8504a4eb380c782818f202949ce2318469083549c60c1818f1b5548e678a818f1c39462638191888803100416f47d18bc619f437587d090fb48e443e47d1843e181234fc7030d3d1d5e3ab87d08e2f1c0c38b47a990b61ea28e2cf791d6e06246d947198e061c628abc26b22ad3dde7bb8db10312)) (q (ReplayFast.packedGroup 6 0x4eb2a85c25d04aa17da9c0d381022554263fd922d000a10caa5ec0d32979541e04a82d3018154160eb91bd02254b0622f92c0a30703a48c15503806e1154916550188ce13e42164d6f811202e2433c8671ade061c6bd54ff89de53c2a7ec319028e0442a7dc13d29f303bc09341fd802207f2a7bd22d0eee044aa7ac03d00720aea3e6d22d0df21f341b754f382ba13bc2b854f182a203d408f54ef803a019405654ed81160302a75c4630ae133765158cdd02da3132a74c1590245206609488190aa9539e07b8120a9830544a6054e58f16538e3be8126a9c3008c05654df827e04a2a6ec7f30f05536e322857aa9b305b4a6bc4b30aed53560ad8122a9a7018c3f48424a9a32234a67d15b06f952f63ae94bca99b4a8c17954cb89de4e2a99ac6d526691c5638a8554a993192432782e2a98f113c20684d3086e155c3fd881ea98b52dca61c66f0be94f2e0ab93caa98303d408e45358c2e08ba296c52d0a6a1af2a5fc78d0eea0442a5ec78f03b952ee127822ea97303d40a88138a96f07b410954b3a9660b14a5ac2c920c952cea5982c11cd606dc85454b3a0fe06dc73054b1861e0a041c754af82b20472a56c61f25721862a55c5fd04ae17d2a54c53f0271529e24a8b24a94b05748cc54a39bfa414c14590a8a2c3153436d91610b755286026804b0399527e0bd949da3ba05eca4d8396a3bb1aec8ee549b8cb60a041418876a93312cc2bd54978dce47aaa4ac6f32699524e379936389764d8aa48c86b0dfd454e37284b322a5523e964872ea91b471c2bd548b8dbe1524a44d1d5290f4aac37d54858c061bec21785430a6d520e2d58740a9035164345547f8ffa21eaa3ec88310421a2a8eec59108fe4772a3dc4c30a6d49763ae925ca8f319bc15c54778a7e05ec32d8396a8eb02341c9547382f60e42a38c597228951be43d9147246d4ef613a827927791ece2d191ba8ecb033c17980a70eca1ecaa36c85328d7451ca2154698d9a1caaa33c6fb28cb107431085f4a8c70c348db8344a8c31ef4436545fa3d618fc1bd545d8f7e2044432832309a21bfaa2dc6fd28b3204442b44cd820a1332a2bc6f30c31515642387a2a8a7105421684110a6d51461818762a89f1074243544d9056221438d544b8cee198c24a868aa89309941bd54478c420ba434654459056224ca21c67728831b6c397543f842250f615a82bb05fa02b21f7c66107dd50ee35a833ea873198438d54378b4614daa1ac30922ce0cfc0ad811ea86717cc2825431842219bc15a43efa8561c6c8ea8399075a1afc360943114ce2c7c18482770cde0fba9d4d3a9111d50c636086c915fd50be8a391eaa85b13e419e485f8f56217aa15c3a50e3550a6364839f0e2d45868b0872ea84f47c439754258cc21b248ea5423892a16e299ac66f26694d36388934c8f8b1f4410f88450f8a0d6aa10c029004604cc9cc541f85920882a0ec31d03f9506e09c9419820203fc35e4767819602a43b387eb0865505e13d94158452504e34182dea823134c0778114a81f0c3c1408394a81b0daca05c7cf0ef1502633785f684470d543008222a80f00c4068874ca80b182c22144458c1e148c2225403819a00c402280ef0eb21dd40c78112a80303c40c18112a7ff11c431853fd8daa17f29fdc7f10f0d4fe603a80aca7ef1a043a053f58c624fce03d856ea7e303a425353ef81ca12929f6c127002208829f5c6a90d66140a562d3eb0a9a152456253eb9592151456a53e982c215ba9f3c07f00ee12928fac66123e94f96228875c859f116c34482cb059e09a413680cb22e54f8e1b88408a7c319c49efc6d10e554f760a480ef0a2204aa9edc4e109e21af29ecc103011a0e240c053d7861a0dd29eac1030d794f4e0158440a7a303bc08953cf866204729e6c5f1236d1dae125822a8b9b17342b8405b80be016c03081fd0f361de43b581110016029a9e2c05f00b6003400893c4a797149409c53c981ee047a9e3c6130c614f16053937302254f0e2988440a7830234056479384461e743c953bf8bb2127a9dec30d005d4eee04280b8a77313bc08f53b780ea15ba9dac69b0d464ece8f593b1a2ba0dea9d7c0e5015947d68fa91d4a75b07ac1005233807e48ca009d22d00c61e0c3f8812b002610ca9d5c4c30a754ea640886fca74f1b5c2608504a74b18cc8f553a38ec621aa9d0c30711154e7e06480c71fd54e7604480b6a73703540658e48a16b116422990b49d9f00cc01b80351d9d43167f790c50b6e42fa9ccd2830a7547fe371920f23fe21629cbc6b50d7614ea9cac811111d4e4e0f581fca7230eb49c7c6690e354e3610d9172a7170574091538986220e529c3c545021e4e1625584d8a707038405853818eea1dfa9bfc1fb22b14df633f91eaa6f71efc1915379821e0c8a9bbc6c10e314dd63639298a6e71da43bb537184fa0e5a9b7c47709194db636d91eca50b4a141c7536b8cce1c6a9b4c69d0c7a15d29b3c893110a1cd48f686330d2647529b2c1fb083a17f29a4c6db26914d8e36b86bca6c301d408f535f86062192284c4ad0a1121861cf8860a6bb0ecc975535b8d8e1c623efc7df0e9d4d6636e8864a65b4cb41c053578c721c5a9aac27305c54d4e2568576a6a31a141f38740a69f08441a2534d86124a148da534b87121af294dc6d525354d268ea87af23d94d1e407888ca30f) (ReplayFast.packedGroup 6 0x3d2402e85ff0c26428402a90a52a7214441b394c680ab041c8498241207e0924855841f0be6427c11d90650c26428420686110bfe17c476e80ff1e92016402a8d3b0c2e15b42b381610b6a3f9c3f986bd020a1b5a3f9c107212603fc7a4805900aa040c36bcf930306544c1af88788c2f03fc7a4806100ba03b428584370fe21e1c094453582c2547220fc01f003200a401184c11dba041c84982492156090481f823b20ca08d42f885f30a0a08bcaa381072126090481f8249215617cc84f801f003200a401184c1099e08ec83280611a7617fc309861121421af4206810308463e4c3f787e90fee1dec21b94010a164fa47f343398c1a18c2083c3392156090c81f8029046a107c109866f047a419411582730572041c01191c30da655c421593f92a6a03641f99354883f08d40148339215608f4832822f048640fc00f80190046041c26084cf00c201740768d3b062a0c3408c832929263b7430b811521421dcc3bb87f30a6a42940b195470ade01e4234846d213e428c206841f2a9a558229ac77d01fe3d2402e80ed2a2d0ce600f80190052008c08384c1046a00ac69d85351dba0ce485084652afa419411b903f27ae1b5c194844528654f5eac385f1286514d608c958e8673007c00c80290046041c26080ff1e9208d40848339062a561c85285110a6a494636985048a6b08d408384cf00c2017402c846b2b0e42941ba807502be3f9cac492508673042408384cf01fe3d2402e823501da04543b9877d0672427c29a9517214914d60b185ef2b0e4f5c2f98344867303b402e8107099e04543bb87f300c21034211410781fe3d2469d85352142546c18a830d020e0ce476e94bf068a17cc84f9539214a55e48d590a8aa731034030805d2822134c3bb87f3084552fe36a951a8673041ca8d830d046a00a469d80fb067254e435e9065084318441174107805214d4ac08235215608f4832822f0de617fca8d830d01fe1acc121903f066a041c76e90a11e92018402e8059297e427c2069591214a058c2b6856708da01e42da90a308421fb43c681dd2ae5564602e85110c56531aa5fd0ab048640fca8d8211066a3b7418a80ed0046563403c846708d2428c85280ab1bb6559c02e80590b6e063ca5f558d805610b2a8dc235005200aca8d958d2156090c81f957106ea01f4216558d8a6a428407f8f4900c208d40149587214a1444ac6822f20ca08dc81f85f3213e1034ac78edd09a6108c3f787f70efa10dc10c93dcab1f056c1ba558d81fe3d2485082352b0e429402e805901da18b41ba807502be3f9cac481dd0f16562e3be9516ab1316d42db84a52145561e0b18374aa3714d485080ff1e92018411a80290d5256041ba816302b6429476e85110be240fc11b9065045e17fc2f7909f081a134c21b951b0845560611a90ab047a419411791c30c3155f6309822ea97f52fc0eb55658a16110229ad5810a6a3b74ab295668a6b08d40148d3b02b646dc1ba95390a6a4192ab2d5812afa429411a8023003e0064014802b1a76561c94195652b12419411786130de642ac35e8243061a40fc2169570ab1355f485295870a165604030805d00b208d469d823d046e42ac81f85f3213e134c92885b50b6e428c8548529232601d49eb5251a4a20772ab2c23508ca10f4ab2558781fe3d2402e8059046a00acac281dd0f1a1dd49e9807d08be0dd484f8315282156162db90a308c21102ac0d57d01fe08d435686af0daa0dd403e815b020e56049e9558384564192ac0c6ad0d5203fc29d85a7214e1c7cabfc5810b3555f60b184630ada55ee28e90a8aaf3058cabbc4712aeb551c2b75573a15217247f34421884212149e08ddaaae3530c109556f831255a6ab68ddaa9cb53940ea40ff846a55a4849815501fd1e5e00f801908ce1e5aab6c0e1015955ae0d490a8aad3090481f8249215634ec11a80290476419411786112abd03fe07f8374aa97552c7355565a15608f4aae40ff9a7603fc36a941881ff0c5407a8edd01fa3e4c07f80ed0d520d04ab29567880a3f9aab2c05d00b2060c08887750f1a0752ab1c4852ac302b46ed555f8be25062aaec22f20c9556e26784d32ab310b484f55578822117c216456988d215a2aaac0d1090a02a2aa9c6f92aa310148494433889a10ca930c13f24c204a2aa7c4bd0b1d553624290a709d6427aa7cc7cf0f094e0609e938129f1552e16c909caa93118c22055478b8e42a2aa2c0fd0271550e045954181b202b2a9fc257232154f607a8138aa7712f42c55539847608dc8498335207d54de07b93b8a7cb01249f255358032007c040553383e20c4a00bc017003a020219bd1b7023d0ca619b83290d79502ea058116aa630114917552f88da039c24f552d88da54ae28e8440aa5313ac21652b180921034958552788de174c2535401828a50020efc08f01221972004c03303be1e343c787750eba00240895525859202e2a5bc24b296d53de01994f6aa4700cc0a4845929ed548606c80aaaa3f12ec2a0551d8072038404053bf88da4efaa8dc7ed0ff14f86360871687870f0c9f042d385a60b5c32e551980f202b2a8bc51102514f1e078831d02210a7603d807d278d0a4e1498639053949469288554aa2b1d6c3e7836aaa2704fc0799261024d5446089925f0aa9543e120835106d54ee60ae93b8a2f701e48bd550d846e))) (q (q (ReplayFast.packedGroup 6 0x3147f390a31cd611bc3f48081214a054c1b390a10b820a421b3c3671e910a4600f8019005611040d594208153376c15e80ff01da3b7408987770ed21dcc3be813100b240fc01980550046007c00c8029005634e469d94f7089202a43f9952308aa113c84f90a1085a13042e094190d7a3d240818f932afa021c83280a703d60a4400a8475090e201c20784b502511fce76e80ff1bb60af409880ed00aa53dc224802b214a1fcc84f842d09d6429a3f9c02b0896114c3f990a0815304c4076805529ee112408987790f9e1ddc3b4801f003200ac69d80a9010e02147c98e6b01fa04140818f490d7a4ac485284452142113485180df0102058c849831d2a1e06d484e52b181da0154a7b8449022600ac1b390a10b83183c22142bd9dba00ac26782bd214a15b6269909f06bf11ac21642bd899e03fc02c903f1dba429c23882bd1e92055c2b642bd827a11c401980ed27f23f9c066835f02220c74849816305790d7e022847100aa00ac3bb922d0ef642842259558857b15c42e090a881ff3b7415e84cf06be531c6ed81891f26429c07e8f4901fe4ac485293f98ba205842b852b181fe2e3e015955a8a6b11c429a435f821a133c019805501da008c0158fe70306063c7c98ddb214e03f4a5f8f49008a03fcaad90a52a52427c9d790a308a648b43c8878329be142c2b385b503b90af676e803300aa03b4011835f27f23d2409e82bd1fce060c0c78f931bb6429c5c790a525624284a5f94dd08b24ebc85154dd827a0114019805501da00ac91687910f06537c285958503b952fe06193c0a563011422785112a2e1e0c3c3922d1002074c2aa4b8f9fce04f4022803300aa03b4011802b2a52427c3bd90a1089602b403a80c3245a551c3c1856f0a16537a15ecedd06be4fe47a4813d00b240fc01980551a7652fc7c981050206531c6ed90a7057a54d406180e721462e3c85285d10ae215bc276954d09d61af484f852308a64ac48504b8f81ce428c061813d008a00cc02a80ed08b248b43bb8115063a554215ecedd00b20d7c9fc8f49298e376c853813d008a40fc019805501da00a40b0815f214a424c19e831d022a1ddc3cc82bd272641941b3957d21410af602a80a1014a48b422c90a30baa2e3c2a88b9285670acc32782bca98f008cab654bf804655ba9fcc01f01fa3e4c0c181891fce376c0a9951c86bf01e407f835f1e9103fe23890a502921194850844901da562c07f435f804603f47c981078312558202ccedd004601647a480fd1f26041c7f393f92ade0d7a9fcc153099e17cc84f84d3214a429c23885d10ae10d7e76e80591e924fe409881071fce054c1af805501da008c00f801929ee030c040846f21460344ab053f99a7605240a390a52126557c9ebc5272af104c601494be820f041c02c8f49003e00649fc93d7214611bc0988080a97f012402390a12afa41929ebc0591e9203f47c98edd01aa52fc852815708e24f5aa5fc0d50306051407684d30b6e54129fccedd00b23d2407e8f93030605141af805501da00ac03c807501864f5c85284d329ee012485093c321514f5e76e80591e9203f47c98183028a0d7c02a80ed27ae133caa394f70ade012429290a0a7af01647a4856d8ada4f3629090a88b9b134c85285cd214d0d7e02c8f49005611241af90a10be6427c22a90a50ab7149422040598056016485085f3213e156c22a8453214a1fce85187efaa5a42a23f4c16101ce54d22adc0592142156c3bdc4650daf00aca9590a88ab7016485085f3213e119476e90a509a61b5c3f990930ab6134c232813d01da00ac9e684250fde1fb43f4877d10361deca0884410a1604ac1b08556a79b008c0568ddb090a429ca9390a28ab7134c09e804500660154076801f01861d34031922d29ee1df440087e90eee1094a0888791fce063c6ed80e52146049c2db83610ab51fce3f993a780ea0dd243cc0752a3a039c6ed848521451fce09e8055004600648c880ad02be376ca018fe68daf17c476e8059214217cc84f813d008a00cc02a802300320c54186821128220d043bb922d01864644055815f1bb603347f344218046007c00c8029274d016676e835f00b2429421081068c2f03448514421827a03b420684d30846562c3f7436781da562c3b9405986be016476e84710be6427c1b3841f824a007c00c8029018602040b1816121264a047f383510456031caa54367881a11c409e804500660154014874d0eba018c3fb878f0fd2108c26783672a6a15c42da81e703ba3f9a1b3c12502c64a0411785ff08690d7e225810680b33b7409e80450066015402c90a508e217cc84f840d06be42a41b380630fd2108c26790a70b82159a1b3c01f0032030c04081611fce033406a8ddb214617149f7435f88e2011402a80ed003e0064285812b0f0648b4061808102c215947f380cd01aa376c9f790a280b30164083c5f3213d03fe09e804500aa008c23790a3280e0186a8c8dda80ab018407f8f49020e424c12490ab00aa1194238846b2142429484f83671dba54e41af805886cf041c84982492156090481f823b20ca08d40148d3b06cd01560839093049242ac120903f0476419411a80291a7601541b3c4212799015608390930476419411a802900aa08ba02cc4d3081a4f74a6e842280ab041c8498241207e092485585f3213e3b7411d906501fe) (ReplayFast.packedGroup 6 0x1124237846121564284288840d2a2e1e0c3fd8436800f01540768023003e006476e8059215602a415e90a508ba018407e8f930aae00240a980072146039c3cb8081213e118426990a10092041ca7b400780c200240a982bd214a3b7400384d3213e04040248043214239ac22f80db2a69040676e82bd214a001c015810100f2556a080cedd0046018407e8f9300120af485280a900b242ac22e80550aae00cc3a6876d015a376c04380b702bd001e004806101fa3e4c76e80232ade018400481530aae016485582bd214a11740548edd00aa03b4011801f003253dc08980490086001c3bb90a11cd61da406d808108be427caaa95688013155c03080fd1f26016485582bd214a11740548edd00aa3f9c0c18101214616dc099909f09a60022099c0fd1f26060c22e805501da04cca7b8049214242a429892c0826716dc07e8f93030611740198055171e117c850804924b9040676e806101fa3e4c7f381830aae016485582bd214a1174054805501da00ac08084670872007c00c802b0092010c8508e6b01be110409980808203155c030810100b242ac15e90a508ba02a476e805501da007c00c802b213e134ca7b80490086229c8508e6b0a0a118406f86a901024f0ca1084408adb06f485444378baa10da2abc0612152127e0de8e6b018e06a47f3415f834a39aa030c05921560af4852845d01523b7402a80ed00563d24022806102be427c26994f70aae142c28890a921420b6622084610dae428a0afc0611e92016485582bd214a02a476e80ed05b2057c7f3849f0aaf044c2e08772893f11745c780450066015423390a301aa16dc92e42d98056142c28890a108be11020afc2d92142117c0308f49008a016485582bd214a11740548edd00aa03b401585572126057c24f95348aaf428422f845d01da00ac37c955b0226497c2ab42d980c23d24022805921560af4852845d01523b7402a80ed004600ac2b682d927ba1dfc3be8775022602b46ed94072146119caad42d99dba016485580a9057a42947a4804500c215b416c94e11bb5018e3f8806285b300a402c90ab1e920af485280a91dba185c115877901a203148518e6b0f2e0b640af909d06a2424a3bcc04508ba00cc02a87678b821d3230bcf4920ca4a041aa83f08bab17fc300955c8adb117402a80ed005601e424fc0c30873556ca7b40619e92011402c90ab057a429422e80a91dba00cc02a80290ada428428880611fce175484f849f0186038406d93e50e9a376c735876f0fee4eec21c82bf0c02560a2eac2bd214a144402c90ab08ba02a476e84d3081a108c3f6881b2aa6155a24fc6172146119c85385d5093d185e02c90ab057a42940548edd008a117402a8023015a376ca0385c18efa216a030d0ab214a1174011818f00c217022b6cf49004615b403c846108be428c84f95632152185c36bc0d50b923f9a30bc2bd214a3b74269804500b242ac22e80a900660154a6945c9819606ac735456d9e92011402c90ab057a429422e80a91dba4f4c28585c10ada3f9a2e0c03300aa008c0158183031e14d47c98ddb214652fcaad85b70e2915b69e9850b1e92011402c90ab057a429422e80a91dba00cc02a80ed003e006409487850f061e1c3e7922d1002030c040815f21261be42ab810f06dd12d63be841faaca04a215ec2bd2142118c36b42bd896a428c15e80c3277d0af615e8fe7096a428c0118edd083e14d60c793af1bb512d602c90ab1dba00cc0548055057a3f9c06a93e50ede00a4854841f03063e4c0db81b91cd6427405d82bf045652ca20fc04900aa0164855845101523b7401982bd245e3f9a15ec0a900b242ac76e803300aa03fc85182bd214204c685481a3035604c47c942bda152118c0b0851d0b9215ba148c0fd1f2600cc02a81a5026339ac06593e50ede4e7207fc46d0fd102a676e814721260514ab340599dba007c0548059028a05247f3853521490166054813101fe016481f8edd00660154076801f00320a4485284710a6a3f9c15e80812aea030c06c80e50a1639ac851841f10b63d2407e85251f264284044844d263a02da20fc77f0efa1dd43c5811303ae133c2da8570857b11c402a80ed0052055c0b18f4921260c7408887730eee1de43b687990f9e543c84e82bd096a107c11582bf05b202ec73544b581da11d608894e30ee5103e2e38566857b4eb483242919dba03fc09880a900560a44a70805501da030c072952321450a46267856c81533b7407f81311bb60af4054840f214a05242e080ed02261aa402a802b08ea12d414894f7089e0d9e22090a0852354d48528149019a03147f38e6b02a60a441b390a08b830154076844908de185ca7b44b58a16376c15e80ff01da3b74054840f214a052408987730efa11d4a9a813302523d2223ac0ed0292044c3bb813100aa030ca8185ef213d103e098805501da007c00c84710bde427c2078f49027a11d40409575018653dc225957b214111d609e805502c21dec7f390a10896500a207c47102620154076801f0032055c04080c3081e53dc22590a10a4a55d2207c0fd1f26021c00c8471003e055c040805f028a051c7f390930fd221e406d9579214639ac2858525214210343b340a99dba34ec054813d0292051c7a490a521264f5ca0c40a99bb60af407f8edd01da007c00c802b022602a406180cd01a2)) (q (ReplayFast.packedGroup 6 0x16c49fb462f88e215c230bc253042517be29381388bab116406b874c8ba3039405845118da617ea27ec4e909fa1af2095c51101e604aa2e6c6f30c39004e009950900061e0c09545c9805204e22e2d3430425170606e80c12a0e4a2216dc27f05b64a222d4c249029e1d722b6c0e30209016e9e2805a8ab703949e045578c92195415a45358f6e1e4225ac0df0181127e12d9182888b026c04c865c887348341174437861600ba212c1ed0ed5107e38892e8881f4ad4181932087e3118422142e580f24eda16ec2e50caa0b72166c67905990d9e2f18675108d0b662d485b119590af63369468854746d436882918c9e1caa0ebc27305ea532415c41c1912a1cd20afc68507c209f420382e28267081c0fc4131898616ac2c4412f8d521ad41a04113873a0df2082c08d01550406330942881f71b04a47409d84f2027207ac26b10d102de3248740815316b48d3406181de4e0200cc13d27a1001e916881f0ab1001600280192142001c7a4853121510016015800500fe00641b340558056156a00cc0071e92001403d807f1a760064227844b08a2429484f90ab0bde55d42939418803300640038f4901ea3b7407e8f93000a008c030906504a242ac02a818303123f9c6ed93af0522428a02ad0a9000e3d2407a8edd006601540248019000a0184832824b207e093c84980fd1f264f1c3bb849f245901860308e6b000e15b47a44061800e3d2403080c72ad63f9a030c0071e9203f47c980890092006407a8edd006601543ae876f2a4a42740df90a88033001c7a480f51dba001403d807f029242949e69574800f001c002807f0a1601ec00c95752149017e08293d48033001c285800500fe00ac2888366800f00640038fe7000a01dc03f85df094d00660038fe7000a03b4851801900be04f40a081431dba424c852824f20ca01841f88355025d01860028255207e093c832807700fe008c01587850efe1e6c3f68061213e558c212950d099e0c54a74406189e610b200cc045000a01dc02a80ed004600ac00c8edd01f203ec05481290efa018202cc2a30cb900660038fe700b2011442d878300660154916800500fe00ac22d844d215642843178442800f011402a802b027e001c7c98105020603dc76e80330032428c06a80a90ecd00660038f9301ee3b7409f80ed004614d4a6f877f0eea044c26780b70032427a05bc4cf000a01ec03f85cc8033001403f958c800f03b4a6f877d0f16001c00c90a3027e02dc0ec40ff83d6088205bc5b527ce001200cc045027e03b4a6f8783000e001403f80550056035493085b7214a429c0049529213d002601b84532459001e002807700460614ab0400580aa03b4015800701ea3d2402280091fce04fc00290a3020239ac06380ff214a00640728ddb006204c4850813329be1e0c916844b016e427a099c50b215217148bd84ef214d04c600290a301fe429401587ee81ff04c40048fe7020239ac06380052146001c07a8f49027e011402a80ed005603fc85090a72a02427ca818783083d03fe0048fe7020239ac063800701ea3d2409f804500aa03b4a8b87832a0603fc84f413180123f9c0808e6b018e0014851800701ea3d2409f804500aa03b4230846d08ce4284852909f2a2e540c3c14101800a428c06f81012a86376a080c007000a428c00c90a501fe427c07a8f4900123f9c09f80f71f26011402a80ed005603340c2810103ae540c3c181292a2e142cac290a08033007c00c815d08da0202080c0ff213e00dc00380f51e9200247f3813f008a01543c787910eba540c22490a502ba54d207fc0052146001c01580b7aa02429a002c0091fce001c07a8f4901ee3e4c07d80f900aa008c01580a9016e376caa08101000a03fc855802b000e03e407d80a900123f9c06a80f71f2600a4735813121424e743b787eb0baa10d2098c101006e427c003802b08be10b427c90a6820300ac00380f901f602a40048fe701aa03d47a4813f008a0154076874d245a1df43c881290a160404850844108c642942db81dc820f118c0404101800e03d47a480ed00123f9c09f80f71f261df4094850b024e1db406a9517214a42a40ae939d1cd6070484e835121260dd408c840e81ff00ac00380f901f602a40048fe701aa03d47a4813f008a015407681010e9a1df407f81292142142ca8b90a502ba55da080c037006a427c2f9903e81ff1194076800701ea3d240048fe7005604fc25a40a98892116c22690ab0152428205bc1850062035409f9530815334ec2298459213e03fc8524009800e03ec07c801f005634ec0ac8009214602a4a9a951d1bb602dc22d845308b21134855909f214a428407fc5ef088a1af205bc0f71f2603d47a480db1cd6021c01880c3008a015405b876f214e1d740a190a50ba253ca054c00701ea3d2405481412aa102a605490a508c64284234909f006e11c485580092146015409840a988920024851800701ea3d2402280f71f260154014802b028602a4850845f213e00dc07f850b21520b643a6876d035606b4735909d1ade0afc11580892a4a419207fc03701ea3d240a1804500aa03b4094878300b248b2054c00701ea3d240a18009214603b4ac580f51e92050c2248079008a01540118061a80e558202cc5c921510026003815901ea3d24076801f003200a407f80e70f2e4294040909f0286) (q (ReplayFast.packedGroup 6 0x4d02353c7050d4d565eacb9334ab8721ec8a3936cab8319dc33091c0a85f50bc43d503f8faa40fa353c2d10d4e2194920903f911e517a168c643207d02ce05982d0ab7f072c0e395bd81260302addc4690ae156e63568540ab6f14ec29c84c50885473e3868685239d56d62c486b30e8152fe2d783e902f652fa909c6f10b62484a648c4ad24121d44a3a857b25e23242984c1fb0d9a4c22ad9c1c30e7e071223ac0ef027a11d2ad8d2950251550622295409b3706546cd55afa7ee52b2411c82326a556b64218604ab570f9c94f54518dc25142ad4c6810c314e8e36f93a322ad569e87c872722595566aac8128a5fb1bc434292fc906f208441b55a58d9a568e33685fcab4316c43a0559fa2ae2ec297ec5b125f9567601f803d0bf95086a10835eab371bc429b559995a21734572541da77e11b497a475f8c425072380c6c30fea204438086ff0c421a743af85f4aa3312aca8c55978c42455a9acc5e326b156562a39593a2ae5196a3284d4ab231f04443558f83be02baac6c58b0d79222e18386c71115562e22e8006aa0b54141c0458b8616162aac4c4370d795616013802d2a7211f42e18876911712ac44555838d124472ac0c229264155f60c48dc0aaf7043c487488b8dda222aabcd17523fa12b40b69550aaef060c26c5575809e014430f55738cb60adaab7c2210f421e0aa69c67529a54e8637093a0aad751744408718a8bb1b84a2e556988ee122aa2ec30328b9107e36a841eaacf087c42646058cea188c36e8604aacb1bc4a3d55638cde17e2ab0c497019a1a3c31e848aaaab0c0caaa555f8c8a09b4246803122e5136e019803709b5557631186dd0df954862f19520aab746dc090526d805600b49365559802a1e0aaaacd4328b9554e26186bc8fd71bcc3f551578d86455aaa8c57b0c8a0dfaa01c6c328054ce62559338aa9b025c240554b800a060c0c78f931bb6400e04681809def400c0c78ef6a2af1b7c8ab485f90be1a3aaa3c86d083a203c26a554180be0602a9cc5a509911f9e3f387848ed31da4a3a553183063e8aa96d5172a571f54a94c57b2a4f190443255259f46539c77755238422541c013943ca7a309cc9ea93d103da0ad2a90c6e910c95476aab94aca6531eb441082cb0d1a0854994474f8f361d3aa8dc621266954662a384d8aa2f1c24413882d10ca49043218382a8bb1b0ca2e551388d210b2a88c64d0cb60aeaa87c27b045207e2a84c03d00720aca1afd3fd06be17daa83c7ef06be4cd29a7c6d5269d5416351882ea6bf1b849af55039002072214cc0a50cd60a62a80cefd1bf6063c80554f3832a402a209c413090153b60ad93c8a9c709dc18483b7072953865298623149d537610f93b4a9a7188c34654c784fa0e4aa4dd49b23ba0e52a5fc3970caa196c3a086b30b214dc61f39370a9672084347549783f60c92a3ac4ad28a951a67d18ffd030a37c2a2dc1910326361aa2ac4770af5513e0ef80aca8931db42ea543ba87a023415d542981c602c2148c29107295086104802ea80f501c7f3541da89e17d2a0cd39d276e10b21f2c3e50b1950467bc818d1b65501e6ed81851f255016aab85faa8071b7c2a386fea7ff3fbc77181831f314fde028843f005d4fd63298590a3bf477c2bd53dd81ca04123fec7fd10a54f5e03c80c09a8b35146a18762a1bf439477784d321bd4f5615c954305b94f4e256857aa7a30ae4aa19354a79b013402581caa78f555c2fa93c588ca474a9e1c439296e18442fb53bb8c6217da8e9d4ab0c6217d219cd4b70672474a9dbd39d00fe11ac9db422da41a08b29dbc2130bed4ed636e86750c46181495786fca75f1c1c2568862a75b48348e8539f82f61694a4e539d8bfa52ac109539b84fa0f941cb539388ee191c4179241105221fa95bd1f909664adc4465381811a02ba423c84710a54d0e354943aa6431a0c16f94470c35481e310868c8b1b09f48da458b8d760c3490385908997162c2c684cb263b11fc01744c9899211f42c449b9874a0e8c4dc52f9a7524db2974c46508814b36382867f04d60f3441787d710520e0c352857aa5930bac130945505314ac6a2d868ca50b009413a943ca4ff02bc0479474a4c30f3c8c1939526d9497e3d58886a3834b248f54861a85248f443051a7860a0e6ca24518386c21b8437e4013808a004a8bdc71125090e36388838c8f2f1c143cb47878cc21e1a3bdc6610ef5453e357935ca157174c24e4f0988ee3c223f4c6e70fd116a622e85a8a14304fca8740fb8db603ea84fc06f2841088e11e8222a0cb09749ff47c588e24fd2375c6eb0f8940fe31d93b490e3092c43847b7860e1eda3ccc6810f3104ae0a1812a8673094419c4f49828650426b7c241283934ee07284a08daf1bbc36b45ef82ae17ba151c3b90545108608c84209a7311a4a9445db8bb654ba5c7c2372725229e2329404912b03149dd487981964e7a42dc0d72735216609e885a90971b8c42c483d8e12212a40dc03b1079200604595208ff705649e447f781ba541a3f9c0d929d91fc637793f68fdf1b5497c47eb88c249fa0f6c1ed23810d1e22f83468fd30f2c3ed87308f6f09941e5837a8f331bbca5647978bc6453c9074787a59a525a21bc30d086d1dee96494968ef3063c7734777829254423b5c16d0af11da692183808ecf15e425191ea8c6718cc31c93b28daf) (ReplayFast.packedGroup 6 0x1fd429e962903b251dcaf8563d80c61d241da84cf2c2a0af2b1dc3b5057a5854912563980c61d241da82a3099e018c18483912c2b05ec2cc54d5880646926a2c0a5138d34b6a288d4529aa34b26a6c3a922be3534b0a537986c20c0c1d59378ac6f0d84a345635862205f41c85633809a012c0e15631a80633e29bdd37b110158be1ba8408ac5b1aec2c7562b8e060d841d5945c83b32d145ac84ab0bc6564a031c1d90e86018aac9c5470d86564a031c063198d559617a9564ac4f0d84a6e4427a66a548ca8387ef042209e4213915522ee01dcaf156238bea555c96155ff8ce249f2af9c3bf2b5b166415e53d3873a0b429a2d5ff26d9018e0318bf2937753c429c48d18b9a1864467c30b0b1610fc8bc45cd89864d12031cc3f07961b6c0ec86c3099e018c1b082d107320e741cd86cd0cda26ec9b692f924fa223c3108623102217d42fb8a472806555c21285cd14650b461b083cb060e1b6c384903f05a25172031cb9f03b2133c1df95ad00c6153e3f79507266a08448aa802700ee096caf14063987e0f2c9b6888f102222444108843060e1b6c38486c327a62b9446888cf0bc619ecaae93310c4658149d1836506c612bc301868d0df61a2c2a780d700c610caad6c1d9077e19b426795ad0fde541c108927d2a4657aeaab802b005a1954a5686b526864d3c1b9811eab5b2aec9e9cc3f04ca19dc3f483a114414f461d087b6a4fb0bd49e852598cee1fa267bc2650fd133be25684ab19dd086609a81e12b7d076e31186e110822044302834f0df907665f98cc5043230fc0ec925903b649f497e84cf0ace0c1c37087090d8658b44408cf70956151c432859b1ab549f6361962283b71b0c3f886810dde19848ea888125a60b620ecd25903b230746088509183d076692c86c30dc20f2c68f927d1a19015e0ec805703b549f6ad684ad060e1c24440887b10ca47f432095f327a5496636192590e9257ac60e8c070dbe49f4b1555eb8e92496438483072bd633e42d787f11a36178cb1355eb8b5e1fc43618709060e1b8426785672c5a220443d87f522ea58a41d28cf70956151caf5886507fe190c6999577aaee20ea67bc8811022220c4218cf70c0a0d3caf4562d8e121b0caf69629ac52178c523562babda27caad6d5ed14950a6e0fd829aa4b3496460e83cb0792347c97e8b5aa4b31b0c92c95cd290619cc34096231622306c330862323aa47d444182c12b59588e1e48b590cc247546a7c8831102210c4088d4ea4b31b0c92c8c1f2b031b6ca43c66123aa4e8643d9357a28e480a92cc3cb198d353eaae834f0c09316613d95808c331bcc2d684c30a8214dc30c81350c5d26363ed83829317456c3a8935706f5086661f8c590d86588c3a492591a9e086460e89f3180e306caf685470dbe188ca4342198e120c1cb14821919f2589c68d4219860e1b8436183a52bda222c9d08883110221ec4c6898b19ee12c42578843104220448ba86610c4619d4302868d0d1657a437d837d043208741b2816b0e961752b14ca33148e589e31193a2a4b3130cae694830b56194c2c881672c4e30744f98b110cc24962b13d6271a362d6c3e8c623107a49343e85627860e475c43d917506fa20f41d289caac4b059c2d095daac471d242d787f0ac430e94445561f8cee1e1ab0cc16704be21a2abcc3f905bd55961399430a4fb220c4408843102249f460d87f10d021bbc2d592d3180d49f636186230cea455c30186fb180e10bc2a18d518b5655926a7c4cf0ace178c6a7854719ed316693e86c3099e166c6a8961918b212b4abc86e110ca1f5441388812c3e536c8eb8c60a9b705b4a6d561fa3ae2922a6dd4db07053166b0c84cf0b36342c62c8a3d18224dd41d28adb21e20ef41fd8bb706c24362b0cc6c32c3e5864abccc1d13e655e45ea561f98b20c1c608561d8cc2586e8ea9341910221ec43291fd26814dd613283a326ea48f41bd5619860e30fab0bd4e702420c441c85477843e18128eec17b0b5a4774a3b53a58e06218c432888d11024e92b0ad45110f5584e31186028947214425191f8ac2319dc8fc560f888a0602ae2c7070e5e223cae2888caa0b0e8413286652a094e8e36184ab274556562559594ac1b0234ab655c9ab3a555c9e385f527ee182cae4546790221fd4361946709b9564e3b1880d10d6564ab05c1670b2129ee1ce83a114f54ece1e6867f04d64ecab04c2eb0d19581e2518576ac0b19943318aaeac07109c20d5601a906194c09855ff911a456c8d355fda49e04b2afdc0150f2157e632a82b8abef22043fa84d8a74b4e948ea531d89924c742c455f5a3aa1c643348a7b075626eaabcc3a52af157ce0b68a4aa5e348243a892f127a548c69188718abe31b0c5df8cf7021e5462af7c30504d60e02af6c3a50e314b4e36f854709562054408851325a6455aaf5c6c30956151c36f8d4b10c915ae311955d0ad61a329bac3a326e957a636194032aba33da9ddc213276e4eeaaf3c24d05fd579610382b6abc702b415955e1815e4e04048858eabbf05ecaed55dd8de21af2aedc5ad23755086ace9420abb30cb435e55d7898616ac2c855d58b5a130c387853b03625632ae9c1831df5574601e803b0689573e0528df2ab9b1a14a41c6f12905572e1ac81250a751e5e33d8796ab9309e432e55798e3255e443d55c790225572ae2c8652412))))) (q (q (q (ReplayFast.packedGroup 6 0x22be686872d284224341e583070e0a1b8436184cf28f219dc9b6888f111a1fd440885a522b622bc459899109561a9c4328643132734b443449919322264c56b9507042219bcac29619287522ce51c9597138122be40887f527a2099451c88af116621a4a0186d502ce0d742c5834102120762a7ac1c5038e0f7c3f953bda77a50c2486c3cb060e1b0c26185a32a3a51e49b6888f111a1f0c408915b234e24342e794f52a322e92a7ac6e113c652a41b086f32b9524362d184c30f6646fc26481670c9a196c986952b29ea50eca9c9519121a54b2a9cc8b32a5b081c8bc552b94fe0e744e0551d899e51e4a95951d158154ae1e5936d111a456c9e88a26aa3b168c2a7942f2a0d1f0617a927d04e6102432482df06ba1f02a54c9e329c2460a8d3c3cb27a2469c4f15479879652a207ac67f01e95086a108c47188a1b8496e8c3ca8af09fc05f82e2a8435084a2b8d0ca8bb09dca3c5457a8ba515a981c6d5260551761ed945caa3320443e187bf0dc21b0c26783610606043c8c186ff06b20c943108543024a07ec29d85390d525012a6dc6f30a7552a6361961ea8bb05ec29f865b0725515e1ed817b0b4a07949e69635293e071c0378138a843311ca108c44a85f1bcc2619539087e173c29b54218d8656029d2d46b10f5233e261870f0de617344678536a6f3173c98e456b8cea15aa10cc0750431212e311884aa6a31b0caca533d874e4bc613082eb053134360318bf291a71b54a10488b883a123a3fdc63323811cc625687fa884f21ec31f91750e61018e46986c300c60f1c370888b084e0f8c6318a4b1a1a1c2418384ad02da347ea8b952b29b5222e4458743084e331a468c5ad0e1e2342445c06311160f743a4488b80c60f8c4454afd8d864de2445c42700c60f1c36184cf18c6292c68f83a5111633ecb12930d2482221caf64a6384d621d24e5c88123ad109e21388d387b6018a213d219187e19b421387050dc2018c1e386c3099e0fb41ef8a2127a62bf436885990e55109e61f83070dc2018c21383df13964ecc510839d173d18b63419456884f018c1fa83f307da30fc90c83c70da20f7c9b6888f1442204442087f50dc2018c36184cf111a456c9e892f122ae1bec2a1862d15a208443f784270aae4a149a1951c8c5b56742d688d304224cd43f78427268618b4a2948d391a6298caea94770de62b92978c88d22b64f4418386e1099e188499a85f70bea298c21295570c464ecc41e8d2d2b314b4e379962295fb0c1c5db8afd095a05b4a96883c9a9b0e8414c4d2d831607624e5cb1d13964f4c57e4cef86c2500a523c361021e0e741914875a3120dea3fdd3a50c6a18eca1791d48f8308541ab477b8cee1dea2c3d3f70c3d0b6618095c480c7018c5f941d98d865462031c0630d86133c37081d90e860b641cc83b10b0e2f0452483610606043c19187bb0f82166c6858707095a34b23e0c06303b21d0c2c387fb1a360b641d88bc106c21b0c18183991492043c19187c110ea55723fdc06305b20ec40ec87430b0e2f041b086c306060e64524810f06461f0443a87f10b5658c22c3c4cf03b21d0c2c3859b0ff5161e0ec85870fe2018c38182d907660ec41cc86c32bea220c44088431022291c5df92f10c465734acf4a478f7e1b0c1b0830328ba0c8c2f1810f148d1fee36182d900c60ec41d995f51106210c44081d90b0e1fc43818d4d0ff5161e677806305b207643a18587099e166c38183b307621b0cafa88831102210c96987fb87320fec3fd92f1977e51dc57e52d38d86018c16c83b1076607643a185872bea220c421888119de133c2cd87031a9b0764342806304fa0b641d8839907fa0fec16f87fb042a18145df4cef80c60b640ec87430b0e133c2cd870307660ec41cc86c30d021bbc1fd95f511024b4c3fd85b117611fee37083612aa9161e2d781d885b307643a18cc50ff60764031858726ba1ad418886bb06021abc971916b04ee52c438884cf05b21fc49a887410c92194ca7a817719de353417e840704324f34ae491d92c0600ba6a6c2b9015a01dc03a81e32c5d33be38186c319de58a433091d511021fd49ac95f085b3076439d87fb03b216c467784cf0ace018c2c3935d0e86166c38183010d5e1b846a6864d05b2151c6ad95929a9b018c8ce858691131a144444c91875a54022c3c06303b21d0c37086c3099e161cb0b87fb0b36324438195f510f64cf46778d4d25e2059c1c8830126814cf60ec86f10b0e018c26794b1242616c41c787f10e821abc32493b7273a4eec98c9452a5e347f49a94d4d8e062edc6a68ada99232b9c5e08a49021e0e9c77e47fb80c607643a184cf0b421fec1c983910cb658b23fdc17b00c5161e03181d90e861b8436184cf264e0c248da83910c9e059c2c386d5229e484c10787fb26060d7499e886d19224bc4685533d8d86133c37e95e90c421bbcb11458780c60c241c891b50caa07643a184cf0b42196cada85870e72107a978c75125e24cf456d52138caa484a40dc7072c3907660ec8cc68ff703dc3fd881b023e1024a1ac07505fd453e184834501ee50d20ecc0630e920ed426781d90ce245ac8a796150e55076603187492c72133c1da870529621b84366866d057a4edc9ce963b0cee58f41c983910caa196c18086b50d760c442cc9557295a4eec397807b1122223ca5485711086) (ReplayFast.packedGroup 6 0x460c37f86210c56150c2878a43097a164c369866f0a0617dc08494968a1f223c40886ff0f7e0e7419086a706461ca4287878484370d045d2411387964db4446915b234e54aca70930d00af164c53c40158796015c39887c106820b4408980150d86086a00ac34102260c5414382d1002a086e516816d01ea264a00ac3cb26da223433b83410dc20c1c2568aab275e1a9c45888ad075e190c2f285e70fba21a40b8816f0029044e1e586e1060e22bc362830707964db4446915b0dc222bc0898a2d06c2223c40891830c42086c459411382da044a459c3cb26da223c3e183070dc20d5c10a88111556500ca5489cf25f222ca457cbaf1556278a10dc573111e20443e1888d07961b8418380f502da2ef40b8816f145a22c44568361275e500c2f2821a8e63015c1e5834105a20ddc45787310f831b04b0f47318682337c1a08731175e0b443e08993aaca2cfa3e0c341145a1b8418393b301ea059c0c6818b030e07942d28ec529e20714aa18dc28e630d0451683cb26da223c16886e1060e0e749d987c1167d015e1e5936d111a19dc1a082d10dc20c1c1bb89b90d8622bc5558731275e22c445689c10c8617942f381e510d205c40b7874b0f16015c69883f507be264c69749b987964db4446915b15961b044dc877a95972b2c9e88a2c8f831f0c1e5830703ca0f7c3e049bdaa160dd24cac7090cfe09ac4174341932a347c4de83cb26da224441088090cee0d04367866d141e198c23b875f892a1d7c3454d1f8e8e26f45104cef8d8a460a539c205250926f65628995937a287c4ca83cb26da22348ad93d11122208440483410d9e0b444de866d057a56745398d1f155a2e344a88cee9a3f19dc1e583070cc6125434586210bea107424784870c8a1fa40c68382932b0f2c9b6888d22b64f441a08747137a2b6c1688671228a26f43a38995132e29cc5db8cef8fde33bc21484f908064ef49a74cef857a2e2e108942d0fdd086e370835706b21bfc10d81432ab12bee9b29158958f1d1cad64ac587961b843b3c30702da1f4c3b34aab82da347a4dec2d10682222e2cb82bc903340540c98e0286830d043a38ca114360b4433686cd07964db4446915b1122208440486e114e620644de83cb26da22348ad93d111261d4c4488821101219dc1838aab0cc6125434586210c4617d4563841d2c46121c3798645158a12343f44819a7a219b43668677060e29d45c588190cc6125457d868b276620f4310818d111617d2539c66d07961b8418383610d8a0e7481f87bf10220c849849182937b153ca91950704221fbc40c95ea891b198c24a95930b7e191467743418e8e34342a686c305a20f2c3708a73091a1b44336936d1122223c44988091022519c38087530df604241ae86210c460d0499a85f50d6a2aa420e96230cc612544de85bf031e123aac9c4950b7e064c245448d8e8e34342a686c307961b84366866d26da223c449881128ce1c043a986fb06c218842fa841d091a564c0c889d6ab2715342df9585892a2e22246c3cb26da22348ad8891101219dc37083070c664c343f4864513ae06242468b88aaab224c3a9942294e71d1c686854d0d860b441e586e104ca29cc368866d0cee4db43f4888f07422044a3387010df604241ae86210c460d0435a962314454d1631083410d6a588a539c265050e0f2c33b93450fd2275c1d08a729a3f1c2436184ad1a3d534623485068ecf0e0c31f86450ecd4bee1838383107a09945344b99a41215e240cc3df2bfd0b46a68839907960c1c3708819207e20443e187bf17320b4497d83610d8a460c191832106b20d5c37f823d0a921ca43c2c78510b11ca60f58728aa7315242dc481987322e6440c82d125f653461cc9518a5f72e941de8ac0a4b31bcc1a34bbd977a05b44f1521d8976157429c853b0d521bcc8e6c3470a092e663708b98822b4bec08a4b998d82109a40cc6c5103129e60b3879b8b4a54ea394c79b03fd0b4616886c517310b461df83c107320f2c18386e1207e20443df86a70952487416886cf14f20d848c1832306421bfc310810903f6150c2818729239929e61e583072a3229e44d7816d29a24db290ec3990dc20f2c18386a7095240fc40887bf05a2165c3678b9906c20c8c37f810924392e661df83c1073249641328a7285a30efc1688b9907320f2c18386e1207e20443df836123060c8431081fb23d120661cc86e107960c1c353903f10221f0c3df82d106c2460c19186ff06b203bc09e845d0a1e2062a96c6a10af554a62ca85971751545ea8b857aaa3b05b4a2a47fb82da54a2168c72d05a21fec3a442d187320f041df82d107964db4446915b0f6e29caa8cc26524b153865de934515c1291e3618307148d51e61ef81c68ff70e643a387fb077a1b8436184270cee1fa41328ac08ff71b841cc86c3084e0b445d24427860e0f2c3198717084e1feaa10cde71fea06147ce53d386c22e929d3c27305c12c061ce8b00a5f31bcc341861a9a5b538497c4cf380ee4e9a677c1870705264e132867705d61fa41d089ce921b1bcc21e8536853f0a7c154865c8bab1a3434585d50df522be3969421115e24324c8ccf319de2ef2486c3cb0d86587c65e48af8e5a50841e583071a1a1c1437086c3121a22bc33b936d111e1fd44089479116612aca0186a710ca0d84321899313c522ce5d993d31471)) (q (ReplayFast.packedGroup 6 0x5582394c5af132118ee37792d72b5118b63618865106a508c641416b82d61d2a246c16d26a50a6e3168749053612ac1af80150c5a018c2a68a3b15562ed43708c850daa198c24a87df1a02133c2b3866d077e1234408870128ce472c1ae8109268912361df8c85092a123424e90f8891b20d440387d5060e0e842468ad9079255945a6429b8d861b8418387090c7621944e5829a8c7718b4031854d06be133c2b380150dc218d4320863b1ab61d2439387230e3e352c3c2880710ae1d7c50c83a1156a1ca45558b968e531b0c26787292a8e1fba323d209109d0a6e3b4862d00c6153436180150dc20c1c384886510c61d8c9d187a710da203431086ff09aa0d8420e829b0c5a018c3708709060e1b3433686468ed318b4031854d06be133c2b380150dc20c1c51d8aab176a1d24384854d0daa19b43c283bf100e20d464286630c8e1904ac98d4a8c8f153436188630f8118b61af80150c5a12ac65a462d8d86005437083070e1226e48eb888110f61fd4408886522ea136c31685472806455c26a836506c6115c3b486430b6a174c2e785d71aaa191c69947698c86136c2da8d5b0bb217746ab8d350c8f035432388b924b9191e1d295768c5b00541af8cb48537295c64d8bcd0cc622bc36a8af10bf6099405283a10535153e3fa881126a10d7e2a7835f0ed2133c1f196010e8a168230cc9931789153e3a1835e89a319b4ace435f8c321d2430c88b30ed20054370835f155613445d386f30e1e1b0c26786d5131617342a795ed1102204437d86212c464b0c3268051087e555c8fd85fb007a45e22a7c30d0b46130c4d589ad26f20de2268c8b306be186400a86e10d86333431186fb10da1d44af68cd286bf1da42d188b309861b0c00a854306be1bcc29b805109a2153caf688810f7e291c5d3454f8c32153a268c6d512ee0de21afc61911661b0c00a835f09a2178c2a795ed110258ac5d3454f802a334a268c6c3002a34945e395ed2b222bf21afc015099e22cc30c876911a218b433186c30e121b542a78ccd0bc619d4561826509a2059c8fd864d08e611f4323835f0f564dfa268c3070e12099405283810faa1f64998878909a2066a565c6c3060e57b46a792be8a9f0ef42a748d187320e841ce83a515e2153c5e6462d8ed2186445986c3002a1b841838c9b12ae25541d295ed110221ec3df881122ea291c3ee8b97165622bc3168ab5192a076c9ba46d180f24bd230cc8b3002a1d1c031854d15562e9c3b488b30dc200543a38063099e0efc3688acb0cc612543ef866d0c32127446883a1014a37dc581d381015e11fc8fd48d1ab3a16b426188dd15d61bcc1bc88d12c4618bc30581350a812b2e00a8c788c33548ca83854f0caa10fc30c4ac5877e4f7a4e4caeb266a2f1a4c5c70f0daa0c2c2e648b3802a28a2316c6d50c5922be33786c3099e0ef4394462d8b5a1c3c1bc85cd0a86162c186830b0df605e49fb86210c591f7e33a86230fbd1da65658ac500c6272445787690d864bf44ca88b307922d545a88d4f2bd922ce36186e1060e262c1358993116634424c5c6c316aa2d441d28623131621b48e54ae1a47a1f72565c7430ed1272645787690e8a018c97e89951392264c51f48b3874a198443a48af91661da456280630e8622ba562c7450ed31da400a8cbe95571b0c3708361148e518437f4a798cea1a2a3b4c8b30ed122b61e48b028ed3133c4dc80630b321d2400a86e1060e1c2415e86cd0cda0e641fd83c1077e22b46a1836113ca2e5c540816d0ed126e600a874719a51da61328768932b0f8c36b49938dc2188ca3b92af23951e1633686cd0a9a1b0c3fa88110f09233e20e8621252122ce36186e1095a1c2418388b30c6a586a459c4ad116321944e548af8de20f8c2d892fd0fe21d0432488af0bc62d7c1e48d52915f153436186e1060e1c249d788ad10da1b549e986fe915b153425686c3275e1f023efd48123951f76183926a8f831d8c436880d0f0b51948e5477784d60dea3a7d1410e6319348a2472984224cd43f795230a9e4a1431095570caa09cc37e94ad06ba4d0a353c2750455179e36994c28bcb018c671458f892a198c347450f8cee1a2a1d7c66315650de62d688ce868316d43a44015802a16d41a0921885a3058c204401586821cb400a874882e300d43a7950c8227011c022835a80af4cd4a239430802b0f2c3e08113050e015c00a83cb26da22441a082d10dc20c1c56288b1115a143c0b8816f06f2278cab28a17139e198c23b93b3132a0ebc2f285e70fbd0de60b78171115a22c426783cb26da223c40887c30f7e1b8418383610d8a460c1ac86ff0c4218a4369866f0bee285c0fd866308ee0c94190877700320de48a187730bca4c42287c34105a203d44e7850f2aca278a287c30707964db4446915b0706190c07a89cf111e20443e186e10e120d84362918326be0d5c69686210966085497c8a3882270f2c3e08341144e0f2c9b6888d22b60d049e88ac080af0f2c3e08057002a044c1a082d10a1e059c65e84bd0b26163c326865b08fe50fa287c057002a044c07a834105a2559459c421b83223a6a02bc0150682289c1e5936d111a456c1a0830727a22b8402b92fb06fa164c0f285a507be54ec9c0881882270f2c9b6888d22b60d048d3811304361b141e5936d111e1f0c18386e106c20d5c1ac88110f7e) (q (ReplayFast.packedGroup 6 0x21e04380cf014d00463c687950eea051c120831d02220044100558d86c22a8aac4c04b009e0b9a8f9c68d23e61c62abdd37f121d21d61328874aaef060c9bd556b84a208ba676cced07560e746344ced94ae0e7c5064c2b985633b2456c8ad170d30de5f58c7d1932018c61b5565aaca2bc44e183a5154d5596ab28c69075a2832ab2c3a30742295aab0c6751999556e24a8ae8aab30eac07d555388da1292a9dd53b1985551eabd88b6a69b1b54ae8934caa7f03340a2818f03a954ee6868ce4aa57169c29c550d9a1a330aa7bc5a703ca56faa48c6db0d8647fc95f9490a9e712ec90b54e1850603040e1537ba6f61c5aa61c4b325c952fe33386c10c4651f494654a98d82338aa42c6f109865212a4bc06b00ce15baa4ac6810dde55d2265c4c922f2132aa44c03d2a7d01562318055279534b61848d2ca50b19bc1039284a90b01340288540917312f4a4085930aba22e498354818b2654eaa3fc2f5056d22e62ae94c1233222e429c807523654d9e0bd94bf0d6a1aec9b3547588f215ea195c32b2925041e0288106a8e7036ca32ccf3081134061848d00a8c319c439552efabae194ca41526987424bba33ec67d24d1517e33f8692a88f0ff4910543f8e8a330aa1bc18f1be550b643d91fd28a9264e338899290bf198c33c82eb10be0a62a02c6770e5e45741c053fb8daa1c3c23f9588a7631b5438784c30b561bc4ac652db88fe234a247c87b0e351226247863709111a7e96d887a8d271a7c349869927611a4e8f586930d3d4fd6373945ea5d3187c30d841725d14fb621486d304264e74288864d0c62119420d53df8f52220c38d526987921f7410f92690595476e13991daa7a71b54212822b049e0cfa9ded40f07220e4c35786b50622193c32a8283273a52b4208802e85030c3c1408396833306648af53af8852141a9d4c47d08354e2609094e727114ad633392b4a3b71a148ed52e7a5ce15e29d1c70f2aa51f6e352869d079a1f6c8c24435886a1c5a68ed1ff1a3a15146825385838e024c0e5537f8daa00f401d83428a271b5418495d1292910d691e8380869b144c9148435069a4fec09345178dbe1bfc37d834d0a2d4de62d88d1ea6eb0f749718ac0a33f467c118479383d61e4c5c75367a7ea1d029a8c8550ea24c4a9a2c6792c11462e36f918aa66307bc14253118dba5212984c06317f54bee2d386ad0d52159409a853aa5f331040318c24985731a40318c2a8a2f145c310842f05353bde77b8df4a5874b0c62052f597e2005461e52dba28e484296bc3cf23813176625801517fd305e62e8015182d4b0e00a8c22a57f47f496d526b802a2ff2933c01517e949366229239802a2fe28ffc54d1a19471e23b92b697d300545f451a78cfe2c6a8c4c6ad0d5250da54ac3a11529460e00a89f8a29345bc4fb503f8cfe40fa8a1c7af0e6945062a29384a13f099441d503f879a1cd2784d0a71cfa0b0c83e4b1f962a0f2c58f4d5b81c64f024e6c9cd242227da6aac5af267d354e40788328bab0e941e585d49a9f0f2c60a4d2d876234b26a5c6e71829350e33b8734859b0bac1664d3581d21282213c6e7084d34ce1e7961e9a631afc8eb4d2f82ce51d48e392b29a5b0f6ca394d1f87ba4b6432a87409a030ec41c84cf1a5564aca406c80d0b21338e36e86610c46522266fc6610c0a51fc8ea4c958c4647fa641c6db2752510a5dec67916750c9e3df832696ab5554a214acb87c25732555c6670d3a1a4c93391e2950347bc9b391ed10561a748f14a478cd602947844a31893a44ca4dcc4bd0b2616224c9c3c128e1264636985f6931716748994989804a00a40c049878f021e7c9f648d18d7a017c2c1818087770eec31648b98b2654ec2f088b382b24662458c2e9052522be379955a90c702bc9c08283072920b601180750239204e0fd8510901b0244057479b8b261e6a403d1bd022d1f5657087168f8303bca7b47ab88ee20ba3d3c6c72bd91e160c794f28e53019c84f4635877a55922e6c70f0b990b3e33c82ce881f1b24207416b86e205aa316c671228917568c4930c89ab56fc06e81ca89630e741d08a80895f48e481b448d8fba4934a3b435f812e104a196c4ad26821c5c31a863710ca209c8a4429b8dde56a210ec827105a21949208643070105ae12b833c80c705ac24684ab06be018c5cd416b89aa123435086c30e120d841cf956a80c71354389829b06be133c3a280630ace15340b585a10b5e44da0b5c0630a9a0d7c267856709aa1c4c24684ab095a12a414d86c30dc2166c5188989130e57b41d2816b1102440467888110daa1bbc8c791cb065a1884a0292c282d7135436195ed11022044441882110860e9424684af09621b84330955d0c4619d43028acb06ca0d8c2ea821d02d507ce0f9823289ab1234255835f05361d0c659448d8dc20c1c246871306be133c3c280630ace153426a85a11ab51356361870911611236246829b06be133c3c280630ace15346ad87430b41123614d835f0d861b84183870910ca218c413886d0f0a018c2a691cb0dfe0d8426a874313c612341f187290fe2188c5e244d58dc20a6c38483070d86218c409835f099e1e142b380630a9a21b437f91cb0c421d8c406862d0e86135420e86d50bf618ec1fc85a1211a0f8c1a791148c5b1d0c384854d0c591e163a2829a8ed30f8c3f8475f81a6) (ReplayFast.packedGroup 6 0xa52050c0a105e20a4a3ecc027005606023abc1430282439238ec6d5061a0d1226ec495187d135e1dc916689a3137434b84d689071f64920882b110e15ec31b871a853309f416f407387e64d72038ce4b1fae0b0c7f2406f819602ea01fc35129f500f632486550575006e0388073127e01c4037807311ca00fc00d87ef118600f417586790daa17ec31089050d8247d2039c01b007e1fbc14c890500e622fc46388d509060e9444c44838fba48f48a6407380e624141d182990906215400d86d50cf20bac44e4483920a456c3a887dd0e2e1b04492429980de23a2039c01b007a00fc32f93fc80e3233400d406d84c20e8414c87570fb900e672c82c31fc5006e4a3801b12021344037803d007e25c447486c90cce19e43a28967092a4a3401c88831196208434586212ac500e603788e90cf213444b8866712021b24381806d00e6128401c803f00e20a1c13083a905d60bfc6f090b31a7a120c38e401b803625da430c3c910c123be18e8fc491db4aac67748e7831e060c6cf467d84d619f2470c7271ff9237e3839392914b3b7c6ee818f1fd1006e268801b12e1227601e803f2b3a17ec32f920690730c7c18e8de68f0f1b548b34713860a4eca01dc5850301006e389883900361e1c1e383cf123e245401d88bf22fe45ac697892080774acc44187a9119a23ec1d4803a8f0f1e1c44e8915124a570c959489d8e262274b0f47878e26227433b8787123d227636086c71301006e389867700de23b4363801b0f0e238200dc839119a01bc46f88e70e2623b4959888110221b1c00d803d007e01c447a822b11c20d840ed8cef280623cc31088ef0de6186c32485f890731c4c037889d11ce23b447292b310f6451c41c489d8e26227449c89110d8e34ca44ec661079a22841d28713114a19dc3638787113922f6363961e91430f3445e4839a2de2382389c8390e26486241cc6d31356411447886610cee22844a7894d10721b94412816d075624cc46688fc91e323c469888f10cee26ac48c91c723ae1b044cc4927875a1c6a48cd045251a1b044c748f190f6451c36990451356246433b806f11de471c4784919a422246245ec26b28bd1a4e1d18692807701bc470826100e2006c115803b0072227445e80a505320b046ba48cd807600f436a83b122cd22f644e810f11f51f0644888210a1d100633b868c82bf01143e0406f82be25b49d2806e82bf24140af8669267625b20afc96d02be01bc20088cd130624e400a891e880324144b68401264e260c45e8899264a22043df8afd117d100601c803d124e1004461492780de25b401c803d002a100445f490b8cde0ada482c4d112e1057e369815e91130b8c8e182dc82bf269c4b6815f1112242c36289a702be25b4444806f1de226146414889924e01ba0afc15f135632444b686c112be22248af9377120a0e8c993893a91133bc40af89ab00de25b436d803b007e220440886fb0dfa150c1ae85050d764dfc444495f80de4114a61895ea08b00ec01f84bb0aba1412648c03d007e1b4c2fe866f119526ae01d803f097a164c2834589897a164c2d28588934f1d1c0af49558cee471a4a0c045252d249e4938015264e2502496d1e3121f1a74901415f80de1cb4268874880df057c037895509a232440af806f134e26ac3608ef1251a2204408890f0dc224b2487c90f0daa00ec01f86fb0dfa150c1ae85050d7655ea648c15f00de269c4d586c11de24a34440881119213bc601e803f0c421442648c15f00de269c677892c95970a34822406f8e8a01bc01d803f00e61d0c5658c91097615bc2ce850099231b4c037803b007e01cc28292fd0add2b2e01d803f097a49440378073159615ba4d1c6a90a09260e1d9950892cb3f1c18f8ff492b71aec28349538d521acc28349359d8655f47c249039af63aec0c28ea691b7052c77648b78de24eaa0afc96d02be256c48c806312691006139866f28fd057e0af88b6865b1b04a45415f880201c4037932706ea1d0c1f3827d007600fc039815f07260e5c1cc83010d6a1d141ff85711aaa166c1968983130a437a196c07100de0dd401c832d123e2604481963711490cb6363803b007e01c4037837500e61d142b890df0e064d6c43d91fd11120cb48a589150dc2254a444c921120a0d844cc44018d0a0f9c13e806f00da01c403987f1288e10020afc16700e201bc99383750e861a141f3827d007600fc03981b702be0b8c444874507fa15c496786af1346166cace88db0cbe437c4c286c723aa21ec8fe935312c9268e00d80710d0a06dc173822f0dde35524c2c92712160d844d148db807600e44c188cd1922229245bc92d134e2614993890f06c20c0c038806f06ea0f64361827d007622dcaa38ef111b600ec01c8d7907263b9c0d1937a91b70e641da83b311b626aa9bdc1931d71236e46d866926f521d6334887499e333c48ab55e7a45a1f92671d1ff19c5542617a950889a31b3426855d1809e012c32d865305cd573606e95e6ab97037c8d945358a6a0772ae4c0950cb956d616182f2ab5b470c9aa822aab534e2c36a8336a9cb04fca72524fa49e0752acfc4e309ea1af28c1d18314a555beab78126ab331134916559788a248b2110c00d044114d629a82f2ab2b27bc00a8a028f8304f43e05593874a1232ac8c5c30e4e1672088c7270b41029e56880a518fd)))) (q (q (ReplayFast.packedGroup 6 0xed49a694b10d9a1d1c18a84d10e860ce413b827d05064e749db842901ce26a41c88311005e22ec4ab88dd133e23e41d384d893531b3418a94b10cda4e7420e883524fe059c4d494b1133e2e660b9802e867319b41da934d29621b343a3831509a21d0c1c7839306222e648b4939d276e10a40738339133e31f28e4ca4b092a286255ad55b1569267e4ab8495133d0ce6a58866d0d9a0c5419c802f009e019c45d88dd126226f4595c3a726bd0ce63668315296219b49ce841d276e059c3858093088a0ce416e89a993522cac1d38a451432271c6a2c4770b292cae5718ab50cc611dc8e484869353428c87690791bee0b045358d451655039e98284a7137a039c20447bd876a0af43a383150e86330c64c8a55092a1ef41c989a9173245a457783a7014a42ac6fb4b99a7825834a3249a9876a1d0c9a68c990e8e330c36684950cda29543de839302ce30a42688d1708ee198c4d494b1062a1c2c174840326a64d849af83a715de49f45b286790d1e2e6442a5361a60a127c9f8842b25214d7e86690ed069e41e29a9d20d238620d432e844505ea104c9ce534d876a0af43a384d10b31480675e81931af9477e77a8ee7069e3b52672c3610dc21bfa63ec177005d1a4633184950d212b3633c868a90bf48043388277076a50ec1fa916a901f1c1c8ef45958cca1c1c130867905d61a3c42a92092a5a2122268c3b5057a16542cb874309a24d341da917f19ca31f424a8a2f159a02941d384d916820f6493f86cb893a37da26cc26110bd13462ca934d0e864d4c08784d90d9a19b464c91ff17d61b2c18183610dc2134226cd34d0b2a165c9a984d9021e0c543a183b52a7612543de9389101e0e9c8bf8aeea6b70f6493e4835a41a08aa407c49d1df11ef612f827704fa2bbc41a8b6489b34d4c36684d889a31bfc436880f0f7a13449b28324906b0e9c42f44d9a69a1b2c087859523fe19b426c88352846343226cc7f528ce1a7426c53538b2a1d0c50c8a4b14aa12548ff874314aa19b4366934d13f616e41b0870110694d363a18d2d174d47268e48578a68352cc44853398ce24ce42e8872321f54ce63918dfaa63b165c1e1530580fa4c12905c25704ba0d0a53cc663092a29e257ac667289a482a281d4d10a0504ce13a8132915b22b41e583cf15e91a9e13986a6a5d3096412a82b2a5c30cfc185822aa5a300c4067922c82570114095844f25294b262de81852ad1263e326865303be55b24c3d2d125051cd61d8898e801b4a0c8f6873510564da2005c239130e1dbc05c800b001a55ba2b4c15d09e615a2955c35102594a8e129833ea507224c6a1451d8a3a16ca1c1c30702da0e0a934c16d24d14986702828f20b148f6352837ca463053ca8a491182da244290cc477291a4a328acc667075a4f7c8ac4afb814a20243d48afb0911481e2dc88370d1548160f181e101011eae38387aaa3bb10a408c802ea3b3047401482129c1702bc058802326c137ae01880371c1a37ac37c8e0a9397199c8ec44db8d8e272c26d4d3b88ce34ea8edc46709413bc61ed8ef093971fd44e551d9806200dc9b751b98d4a0e0226dc4ad09b5466e3378277076e538c108943a990705041a88c8329f2465a23ac35308e94646118823300fe00b4221401b80364ef28bdc01b276145e600d93fa820f006c083516780365272265c01b0995453e00d95ae8b0f006c2c3437980360de28a6c01b293d452e00d949aa247006c8bc50df80364c7285bc01b23b9411600d95d49fd3006c9fb4ef180364e7a2c5c01b0b1510de00d8436893f006c24f4edf80364b82741c01b273139be00d917a9ccf006c94142f980360be272cc01b23b1384600d92048983006c2604877803621da707c01b233534f600d9190805f006c017408180360202242cde3217e121485b4d31847209148384b1f963e0f3c1e68bd69a5f026c240493399de24cc4354cdf8e1a5772648c2e5277d320e0a0812683330eac0cc4c5d8b6a52425dec0dd28e52eb61fe94d495fb1bc49bc475f8cc61d7a4f2c1912a95103e33c840e9233012448c49ab819256d24d3c0f329c926660ae95a8931f0c249a648b98b4622e24c2cd0d18b905c602381709307194c97447db8cfe1f6a3c9c6c3267108de11b879291e71b0466f40f181e223ca26bc6d509ad22de16a95cc81ff08dc07f45ab8b5622da4c0c4b728e925de1f4936687c30f848ed49718cee2ef219fc6d5067d0d1636a834492db16aca4246398c72557a4b3c7092a09257e13993d4881f199496441eb8e06103a0b8c1eb02e11f7e36e87de929f168ca17494d8e0e4d024a3c6a9278524fe337952292771b1493049398daa453a499c6c528a12496362935e92431b54a31491f848a52f248cc0d52b3124561d683a913c924461d292308d3f1a7c94649058d964e1a480c6f32ae923f611c92a32b6923ee3368ac491eb05340a586fe91e7062ca7e43438daa0d0a478c8f11c2a113c70748f1889a11647084087851a0634043444b82ba567cad44011828e063c00891b888471034225842291d300c4062874c91cb1c44184949291ab01e403b8630919b1b043648bac9197114c22d9122918f00cc0188d709187035c38a436d86da22fea7c812c913b0b141619084913339bc73382c11d050bc624a920b23fa20c4a9c429585ea4d5416e81ed0aad0a4e332826105d6) (ReplayFast.packedGroup 6 0x503c07386770e0a1b34336916b07220e4c9ce831104be0a0c214882f005e199446453df81ce24b47be8bdc925b1d1c0738cc30cee4f7c5f38477092a233c414889112594f7e073874719864f5490d8891111a224c40492090ea6210463a53d5876a0af42cb874701ce287c9ef89f71986285424a867708ee4f5490d53df941e039c3a383b5057a165c50f8a211efb11dc33b93df288135c60c5818d1ae1240e7be890280170b0c00547b7842251d49fb86e106160c0433b947911222234404882122b61edc4d882650cca0dec336820f0e8e27cca3989e88f6f4fdca3a801528f222348ad88911042202433b8211061626fc33287b70e8e330c336820f142a51ce24a944b0d1e188414694730b8951e6a3a93f70dc24db48a454758e8628a2a39c41d0911519e6209447843e23ca9fbc30913fd355636094868dc30c2437089fe903704d40b246e18d6a4fdc3a294471aaa4bf43a186e114a629245218a3905e2285a370ca250d6a4fdca2392fd13d6355436086e10602287c50e84b31035518e232834723a5517e0318a1aa8a31d0ca26c5af0b39511e4f583c9138d50de21485faa86b119c253542f8ce21d22a11c1390385506631091e8a7f70ca420453f793d60f2c51453f5877a49f29f8c6c12b014ea60c093a9005d4c463119310a7bf12549eac8cf11214a5694a8126919f198c4108809090e233c34553c384e64ec29dec62309a14ec6337865c8d27099434953aba2ea451c18383cb27e94e6633b9398a73f1b54aec539984ca0e8c3f45333a66648429c9c4bb0abe14129c4c6f9000d4e1e35786bb09fd4dfe1248033028e4f929bdc149029a053c75c537989ce166a9b4c09301320b8a9b3c42504a24b829a3c07b28694506b0893472281490e2a291712c21415e2a295552c213c1682b90d9063a3c128efc677169921460b68381248621426d2cea91efe063c6d248bb804a477a43ec87d11754d860fa822ea6a727a450c83cb13f94d361e489fa96f30c141838b78a5ab1b9c37186e51811472618291c89577125455d48bb91762a9a964c2eb0cf94a5e0c481851d7905960f08164a4c30374040521f819e034c0648dbd0356359a6e7c05f1b9d48069c28180a3bf008c18951c986062f528dcc3030dce5712595c04f04a2020256ccad9283210b4595491f8296247a829c80924121d4c42049a9860a26a26e8c05f0d7a373e96a81809b1f19e433a8b349a9306540c98ec497d73c1c8798e05032a2faa565d4a3051f2b2c144828f1bc92b2e5658dce97d73c1c879905924c22faa036c2eb00d9211e4238db92002065475e4847908e06449004d47879e271a6a2cdfd1dfe063c8064d41808a03bc1a8929697d70c7c4d74b97915a2da25b0c07900fe0bfa26ec4dd1859237e1d088de94b7193c32495889177296c1e78a8290fb21f445d4b1d963a318c60f83c916b92c765b08b1d079e2f525b0c3cd07962c4252ccaf314b20e6c5824b4d82da128a1abc6e706ad2cae0f885fc95d73fdc7e5831d1d792ba60b6898695b300ac0168312802f005ca9a818094d70714a3c80c091bf099433588de93532dfc1818bd292af2f6c1818b8691772a5c1e48a6a90fb0f341e58a589093456c904816d0ed615dc32291b885231b5418483b90521211ea1b8ef4908311dc3318495259215e241fc1f70cb9200e2618cde86ff09ac1e6837e8ec311f48bc45958b7a21f438d450d868e566a268c6df108220449ac86030a1a1bea193c3a7154d039e19384d10e8630641ed832701ce4c9c3a18b1906120ed49ae83910e8e2a5c0b38beb108e3512073c32701ce1d0c5bc43278e8e039c3a18ba710920c9c1da83db09a21d0c99382a3236a3404971859902ce097c331859516ae29ac5ae89c70e0e11dc24a82f1014a2d34ab488e510060d9c5b045958cc6097c33c859515d22b8c178870708ee2b644728aeb0bc620fca3b4595997e11dc3b08594864f0f6c268874311764c9c68092e302ce2bbc68b83271a8a2d9245dc0e7243d212642480e70e862e5a42fc31102e60e42424c3b507b652c42688743054646d4680872302e60a0c32d86d512ae16640178edf083e10a42fa94ab0836183c232863081cf0f6c07348358642064419247bd98f21d8624a8cc6864f330c24a8c98858f09dc8b440e7876a1b343a3866d062a13443a194b1269a1ef407382e90806101c45d916b26ba49f417e885f02ce0c0441a93c103f61d8416391c9108e0d841938de720de432c7fa818f06aa477ca608f50908f2fac24a8c1e864f0c541b08327108e37a46da83550322363ca608d78908f06540c98eb91fee53041aa8f28864f37440c98fd6858f1b141938849148a27ec50c89c70e0e11dc1b086630cf241c486b8d410d1e0b1c4234849933e0d8460c8beb16321c1c23b86630cf21a3c42a9209100a5154ab486a10326212480882c71fb9267e6f681931ff11d869f8806b26c10c9e6a490ed1a8e37dc83c935f200e30645f589fb163211dc331818f0cf20b1c193876091770ed418a80e7080619b4a5886cd0e8e1d0c9db93f11352013c45d88dd1262267c59549a9876a52c433686cd062a4d349ce8429057a139438589a90d7a0c445ccc02f050605dc1c949a9876a52c433686cd062a4edc9a680e70c2e17dc8bb939d08521c2c35a8609072211145cc43399dfe0c7482940e78cda)) (q (ReplayFast.packedGroup 6 0x42547a5847520cd359e22d824902bd358620c829a98f731ec06680d51bc131ee6d980d11fd5031663d8e49018a36ca6aecd611ace03440658d5c9acf36f40628e529ac3033406a80c71acd0186030909506a242b247fd0c311fe42ea66acfeb1fe63c9c22d815e991339d471d803f1d01108e6c080850845320e0a5813f1d2918063008b3498fb012c06c808090f321e442d8e6c8ff3337c3fc4807828a201c0ea4c7b819a031c6b04c7188e215ba62ec6610d8247ca5ffc65b083529a6a4a8bfe94cf1ad4aba8429086d2996360921894bb29a45338a65182652fc52e4095809602540f784c086df051ca05836e983709fc94482e0919f3bac4678e989827529c5994bff8412130259ec0c91ca52cb631894950101117e028845f01012c96215808095ef008c09c4aa9a6c20fe41a249878de60fe24a8c14503a9252689a85b7227124b60218e3880b73714067805a924b03240678d5c80b73f4c79b8dc5047e0a2c02d815e888311440af4419a582110420c850692134cfc0604907828a201ca9f48ff8092565a467ceab10ce3c0a3e6c45d0f99232616082c51c49219e0798c82822f051ca068116906b3b1c0af8f36905f118c29281570add1ffe97a8cba8ff31c2c3a447ed959621f237bcdbf031a3e0a366c6d506621af231cc0470086391a272c4e5212e08fc82644e58482091482144ad895a1394123823920e913962569063047a426a256c23b04920914836449b847a09247eb44939fc608ec7ff443386320c7c824442383aa494c05c4415a306282a209c10708e24b1a207c1b30a6d0d96126822a83fb09041a890a10f8e1f243be879503fa049a1b1c13d06a200fca7c836a86b34cac01743258d9a19b49e2929085db4264871868921d5044e2568c5c8037044c1da82bd0e8e006c8bf859880370f6c00d42cf8d0e1972136c4ad130d09a6481819310cd050e6518bed194a51dc596401b82261b341da87470cda52c49ce93b72aae10540a1801b07224eec35a807b04da15c4134853d035246c2134c3b50cda1b34a58814300364eec136874704d2044c15e859901ce4b540e786770e5e22444478893104220443a982cf05da0c46a868ca085db4b5433b872f11261d4c2dd85bd05b245842a486f90dee2cf45fe94dd19a90b6624a8c74859f4b5416785bb289631d48e5854918f50b3e661950d2a5233bc5ff42c78de614f2136d50b0812185c12d85f684d30ed41ec94c7028705ec1da8ac702270ed4366866d0932044c1ec935b259e531c0a1939d27760c44134411382260ed415e85970e8e32dc08983b5057a165c5ce80e70cee044c9ea83b5057a165c1368c1519162d4c9088663092a224440487a910424cf4a25868f15be18841749291058e107404f848884db044c9ea83b5057a165c073826d059e188c16c8b27161e29e4a2c8cee85b3188c9998be128da29e2167c6c519122d44609849506c20c0c49d92110c42224444791e9252220243df81fb083a0c841928195091109b608983b5057a165c073826d25221884598893b17e109b608983b5057a165c59883b5057a044c2cb80e704da48445f8426d81ce0ed415e859702261b1436d8891111e20441368cab0a921bfc5aa836117c109b61da82bd09ca10a420e81130b2e12649ea86cd0e221bcc35e831104da254401783db02ee006a136c8210f52202407386770cc6125499e868f09122ae4174809f058d09a6214806918f9050e13e814280370e441c9801b0d6a1954aba401ba44a45ac00d41138e8e0b3c638840f05b21a5c16780e70cee24b423b86630226233c448936d242209a431181db10ae143a134c74704d9044e073892d0db6103c16c84b30d2e0b3c26787470926125c089887311224844134826d966609f40a18cc084d3188caae8cef0df60d8c1b2890712121c52089c0e7125a1b6c331840f05b212e425b84b30d4a1a8434b82cf0cee4f542678747101220843d5825f084633040898b3302870ed415e859709321b34336871107b24d6ca638683273a197422284128227125c24986630db60f3c908888f0f862044089814304d218ac176840084d309a41368639006e45ca0a1c36506b2050c37f44239042210c40484970cc651dc31186050c06534c11c84330ff21ffc3f687b908460bcc23dc0a526dd103e167874717e50b6616780e70cee24b436d83b527aa1d1c366847b16e22f8c3628477256e301c25d840f16220b64967440f87b619dc23b92b7180e1b1436d87050e22103c60d86f305b21af2207c66308ee1b142f1849b02ce45ac54780a5074e103a24dc5e30af6203c413825f262a4d6224cc3db296111ee1678747173e039c33b892d0d8a46e2167c0e70cee24b43828f7d2882223c446920927be0b3c2ba8641124a2e22167d3d501ce24b433b944111261d4c16785bd27be223c40887bf1efa2e24352869719de0d8431091e903f620d2167d3df01ce24b41da86772882223c40887bf11221eb47be86db27aa19b424c849b105e11ec23c88c90d2e1a9425c8b8919de0d84310862b0dfe47a42a981fb06420c941d3803315524d6c5928949079e4e3416748c9876a039c4968f7d27be20bc32083db0cee510444692091122210c44787050aee24940b388ff244a45ac57b801b28ee2e42417c0e7125a19dca20888d241222447be85750af21a840b383db076a) (q (ReplayFast.packedGroup 6 0x15ba116c70d045a13d4279866f0bce52ac2fe84710c621bbc353510787c6071a353c15d236e4f3c22542a7a072387c0c99106845b025c3a286d30cde08b415392bd0dde1a042b78419267e01ec30f86a7084a0ad2153c22d0e8a025c3e285e708d24fa42b7816307c61022116c745012e19bc36982e52aa6101c20183f505f60bd43f887c523a24cd415382070b921e141169301a1763f5c4f552ff9df2060c7d452d58d1243f2963cfe724c31a2480352538c9a4c3a874c6492bf12e562608b948f0b43a43c28ec2a1d354040c981911b051e163c28dc0a1870fa40e54dc5a01e3b1c0ca8dc4812f1c348618739012e13d40ae83bd2539025e86185c705ca1cec38680970562513a641d02b21d23ee209ecc8302790d7ead985af06bd48ae13c80c0a3e71c3402f85af2c1d460e0ab941aa177288424a8a0e992342ec150cec71b8a06247c44097a186171c91592bd0ade01ec39c873b07fe0ff48c191f30e1a56cc369866f08320a6c30f9253054217cc32e80971921494e33786a7056d48ae86185c70f8a1ce439d83ff230647cc38695b30b5e1b4c2f3866f0bee10a4150954d0cb9111e2318446a3e70ecc2d791bd8e1a1b4c3379540a3730a8497f5183a186171c0ab917398e215bc23485e6a2733e0489ac1891b7944ae0ae929ca1d71fc43429578a1871d141f690c305620aac3f887c50bce13c42fb50c38e8a0fb43f887c5218613cc2f350c38e8a0fb43f887c5218613842f350e983063c32861c745077a0ffc1fe83ed21861fc417285030ade01ec0ab866f23a20fe41f095bea1870b94354933f0e82192432a82b70b9256fa85dd2711e2d35ae0c78d6aa17355140e550ada75a18440fa86bca14319dcab04b958da64ebc0174b938da650225c8cb91198612545c94b9197222e5424a8bc097234284a548b90a14312546618bb725162ec21aacb07092a2c42157cf5121960d548374059855e016284cc64d2ae5425645d86bca107363c52e507585b2330a833c7f10c6139b61e486ea816b419c7e990ad1cda378482082c9016941ce0198145245d414601784c10835114622b8451223d3b6e0a28eda906f20dc3474edb82963b6a821c14502963baa2e4c15718e215bc03f84690b92409e36995709d6702e416182c5210525964b28eb31d720c5c75d495192a246f4a00431fa04e0c7c77c831d20a140be0ab95449fbb0c7487041179d7e3f747fc9011069e045a731ce631d7d23be75b88ef1fc9409e18f8319062e3b427e9cee1212a0c7482043af8cc219941d74f718cc251f49914e639ff20c747e6431fa0963bac18f90cc818f012402380431cc5006664180d11afe48bc0ea8e3b1196108c06380191ee10406080862319813ce6238922a92a71b4c3f889530a0e1d0425d86490f8a17d2764d29108e23d2a6bfc033006e00c46bf4c918da6474c1038507292a13020afc5d9192103460af80d0925b01244964e2d848a08fc764413d827a3a440a08eb8900f031c4038f53063a3ce2211ce2d08460b147814ab39c121374609830505d609ac55d8abf15661b1421a4f6995762a12779c049008a3da2704d585173d358695e8d609bbf034480f8ef3167935ce11a82310959359e706902698f738246ef436f808e0114792415f81a631ea068cc7b01ae033c6de405b81a246bc59e805b0d1236f47fc8f31019e0dbc314815e9abb35747618d67205e3fe4124904290e700cc01a80311ae5016e7e98fff1fe63b1c18e805a820313745cf86c50df621cc43688210ea2534c0808d1aa0e30bd426a506d8d1240b2827d04f215d41863f886d30a2217f43e28649260100663c687750f1e00cc00c93e51ed1413e88d8689221d405e80b8689202103468d78b3d1fd603446d9502182c63f2612a8374919711344654f839f063f227ebcfd721ae3d841a990829faf3f5c7a9834f1e813f5e1a8835520e1394e1a8835520e510361a883551fad05c680d8e531e623fe47c090071f9a40847ee808901e60c5c206817092b71abc4ad504d96c24d1c2b7490981b2022c4844e35808a38d2779cef320853d2e31882572b453cfe0228f3e92331a2448c912a80c301847a5487981a621e266ac7f10d0a4a9259ed04d1d7d11062208b3c99130d3c7924b3d99aa3ada3b9cb3d10f1031e00c87730eea1df43c681d501aa031c64448358de21fc441a4c83828a320a823c13f2bfa075241ac3470a81110641a90211e623afc220902e9f8f08fc1228fc6906b1a2441a4b3d81ae2cf2706c247047e0914831904e9c1338343448e089c77418471d5027a0c6411a41ac835089a409a068c49101a23352831c235298a12b2830c45308b642e2823c2410492411a826ceb70d123b1a779c491106a1a2466a4edb9db61a2477950499fca1a247ff436fa35e3afc7e6831d06dd108e6ae84231c5911d618e847491d323a43b68894a087407c0af8f309e7f01240238f3e9c6b011c0218e349f93413412190e89f07090412490609c670114719496592ca0c6418e8fc89da73b4c77982431d913b4e12082491da5359e2488d5d1e6a40e46b38ffc9efb083c22f494b892a252a74ac2090689103e207853c9c67010c71948db84921f3224dd37b11b504f60a38145027a3ca2249c49b092536fe6df8ee09d03012c9304e758186357402580809c77430c22b90b29c73082c1b8833c9b7f) (ReplayFast.packedGroup 6 0xb7c4e383c9141227f45038a0505e2280a077cf032022241c70040958b5e1cec39c873f003202dc0af86d5012e56443a183fb07fa0ec4077822d23e60252116c5eb0bda46f2077c6d51ac20ec42d792870daa1c3407781b3036e47cca648d8f04624c0489c92750f02292444e8e53182629745828b07161e355c46f40efa50e1b548c18c910daa0c54267822d01de17ec71983f9260108b627093db273e4d841169300812b1f1463881570e761cfc36a870d03860d7c28393fd012a4a24534435f8e7e070c39d87390e1a0d7c9ed95c914cd02de0b093e9080a0fdc1ff8c7108d21d0c8d286b512b64a4c8b980b680331d1400c84f3012e057494391d918e214421c8c7392835088e6ff8dc480b7361c02d8eb082033a9447381851aed016e0c78dae80331d141f192872b0e00643f887c50722016c0af80970e5a1d0c204904d267e488435986d90202055c2e4856f08d24182080d3cd209a0afc17483af088e071c0e59385116e4c0409e85430f0a211c275859d02ea4ea40f481011fae0f5c3f187cb0f3e088c991899f262a124c1b54223a1fe43dc7ac822320f1040683a8101092a31cca548c768723016c00c815f012e05849f4840507ee101c63884690e860e442e4906087234fa495e8469250e254c26f859d12ee0e440b3819f19aa08c4980839721fa3f5c8608a59262a0bac5364397875e41d47048c1309ba1b14135839d060a2acc21a928117f10e462c8864d2525016e00c809700b61c9c2ce897707890b9e17589b080b70ffc00c815f012e1d0c1f683fb07fa0f143f887c50fe2111c1bb82e5099e0b9c1c5902f00b508b6116913880b7034439695bf027a413c15f90eb07aa1f943f0878b0722075402d439190e604f489c87811f06246411642e787d245b40e481c70182055c57b40198e86513400c87430e761ce439f815f012e0e443c2839707a6102482681b7036642ec2d782e70846256c278831f10e24c02278c9e113aa27744ed928b13c5108e38684f11b9e4f6a173d4b110be09f40bb82e7009e2e521cbc39702ae15bc2348c710b9214421cbc01907221e141e9873f02be025c1cb95b287a7058c638856f08d240842884397881222dc980439180321d0c39d873f250e057c2a1840727d210140d481ab08d24af42d781a312b60e449528231260249c45c88c1309ba0e7478440198e86513400c42d18306063c6d3401987fa0fec1ff80970e860f1439f82e5003206dc0de82d112b64dc41cb838785060302168c7390e761cfc943815f0e1a4b049ed835f070e19742f58c9105364d8498081f11f9900661fe83fb07fe025c3a183c50e761ce439f815f0e1a4cf41c493db0e1a1cb436983c507160b8c0d9813d01a20ddc2678d2f0a0e12fcaa4801907a640ac116880708463b82116c22d05a23c340088e1687a742ec7048c1324ea0f4c3c082c50f3335ac71847819bc6063c77143d391de0b1472b40199afe04f406885ed084a418c6ae8e35003249d45248e5307a61f8c3c0879929f6232c2288f16a67b0ffc04b8743078a1cec39f870d267a256c1cb864f0da634ba99ec4690ade055cad94d2f92b6141c25f84bd1a5e0a041cb963305061302697c38b1a5e1972963d2c7201d0d66a58885f06b14cae81590fb0326385a97bc1931bc549c67dc90fb031a385a8d0c867214d41a61649068a31f16042ce509b83163e1281ec4372349407e3a285669e7f52e40e34eb387f24d8419f4e9fa96200ba706c353001536f61f68740812f1d1404b4d9b82ba4f22496c0451259359e342873d2b7d31ee18583428f3312b479f875c8aff00dc0188c7a812f025c2b342d19dd6063c6f64085810a3aca121cd671c1a40f4121909a83e349c475681851b05025e04b85cf05ca07c49e081f1012e173c17280ad0122137c16885911b350b460f880970b9e0b94056809104f21c3439d93b083e3407c3b48097203e15fc16892bd09be13b48c7868109d61c3417a81f1053e4bda0f8d511234207c43cc4d9b8e8616726b8cebf120706546de42d18e7e15fc04b85cf05a2407a134c269120635c46cd8e9e8aff025c2e7901f0d0213ac276870d0e4e0fb43f8866f0bfa46e42bf859c9d4b239c7514ddf9b42063c75240efa35e03bc6ef4dffa8b637fc0c78f00a64706440c98d80a62b0e741d58bd8a50f01fc9f951738b9e51326c3c183030a361a895c6490caa4e7c15b4de5831e379280fc0970b9e44ac03e917281df04f40688d7f235e2cf480f9287008a03ba895c09709d613b4987444ba256112a987c66f23a544ae197912aa37b256c1a151a3832636aa74dd00b1b8206347c24a499b2e063c74d49df93be29241cf8a06a27340e47f7868920553f3689c8b3c913b227444c4e478eba1ed417982c1058a391a768cee103163e5a709c18f1c2538ce9ff9271119d357609e8d7f01a22cf48d78e331aba468c8158f35245a49d48248783007d324685d93ff0d1232422e0c24d26c104566de818d1f0103be0778114845b3b447e6818f1b95025e3868097045a171c39f87390cde46f42e0917302c6058420451bd8da613cc35385fc8b8308b404b85c7080e1cec39c85af0b824cd498745c18cde1c3417a85c1080e1b4c638806702ae56cc8de805f088a12645ca530f8b5e19bc369873b0b8e1c342f385f708520a7c2e48d2f06bd0b4695e93e905a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc0b38543030200a402f86d90de6148c01f862111aa55ac79c84a7022d0756175887c822f045c242927520ea137470483050d8a1bec436915b0702099455a83cb1ed1045e85d8474807f200409e80ef01a2111c8278441249e00fa077c0df2aa502d60088093036e02d4378933f0da2030205ac953002206bc0cf8d9b036a06dc02586d10e921c2c39283b507820efc05a8175098602a486f95bf0cb6194c16f8225296e08a48e840b5812606bc0da819f036e059c0c0941d016a11c4317807b0c621bcc02f40b5900203442a1850b088e02d457b82ed1ace0d44823401187fe004205acaf705da359c1a889f313da208c4f84011802205748cc8d9b0daa0cbc25d83ed02ba337c49a401183aa05d40bc87f907da157c26785ad093a02a4329865b0c9a1324aef84c32c0249942bf93cd05c6254c3a493a3005e45e44c9953303d207d42fb80af0c3e18c411a801109be1212008c49d217602d408b801101de21f2008cf031c02435c00890548ff307540bc81750da24f041f685ad0992544c6bf849d2c0249942bf93cd0396254c9d1802f026a07d42b8862f095a112422390bb1bfd07560ea86d30ff136fe1d981808ff307541f6857f0976141c6df93d90ff24f6a6dfc1d5093a12ec1f6857f1b8e377c0e580fd1b7e1d24386933f0fe21d0466f91e70fce373c9cf84e11826420c85f80ef81de385a6dfcdc71b7d377e25d8dc70b621d246dfc70b077e37420eac3ed03a9356623184428487418c12141d583aa15fe28f852703950756932849d0d4e07544a985b1267e1fc43a086d10c9208642b8862f00fe11242348d730bf208c48c680c7088e15fc6ef913883ab499424e86a71c2604d407e851b1b8e18bc0c0808d088e42ec6ac902b1b7e07543c78e1d0d7a1b846e74e1da21a3c0c86b937f2225384e0e585b10e921c2c39283b507820efc3ec9513252218bc03d91ab258a17f26ffc0c70d4e40b46efcdbf245d371e388934a9b8b000ca6f48b586a20d3c7a2489f8586375244dc8b51136005444f41179cc6045a6dfcedb208536ce13d90ad05bd36be7e38fc504823f926c3cb1f1b0e319c1e48c289b0f2c7c5b2403f85da29a401f8af69b03384c7854d7998662ac464c8cf717cd11d6871908b1e1e417c23a8f6e880347b48f884009aef0efc6b5c3ed2982071a030c0611dc1359e888958321613586324864f05bd357681d906d1fe1355e7bc8f890d123e02106c20d172534be8248ff8992352e40e24b918bde071257bcf4f1ede1a247ba4ab395662bdc76181871d592bde559819121352ace77e900b03063eb2534cee51e321a247874a67a1524b548844a5d829604fc7aa4a599f863c540c19036940b38747e18185206d1ede19e87b72349280e212823306160cfa01cc6890071276ea99831303ee0ad24cfc56d0f09256e0a28eee92a71c843a449358e920efc8cc94c1038511068d78440888f02dc04a8689088e44e2492d4270d1d246642f8d010239241e01280ac920745ac96f839291cf03dc0c048cb88e2474a44ec47122ed226625e859090f3081c2fe487198c20e745e04095812a40e23cfc18f1b8d03163cf80c490c7377c0c281831af1201ea0d81c485a3201c75582d11f01201e40382d1030a3602403d1351d7d1f9e32a8649056e44aca9947c582ee0c3c017442388464042080c10123891e7e06989248f0306546d347738312062c6fd46a790f21dca1e9d0bf07a6032474445c9806e00d482d4511847642021e9c3d3217d140e0c381831e0113ce0c28e1689e341747ee8f0c83e307c449a44e39fa636fa270c89d113241a485744df9826382444e889920d23c12249cf0d1c2e06247dc4485a056111e786818f1c2d108e700818f1e050f5685392f71fdd0d7e1ea835f1aee064c76e43d59fce36cc0ca8eb687a73db487090891d120e5e0a08e0c86bf063c0c88dda8033407c3a28018812f0c2443140198032025c17280b0845b3a6c1168dfb030a3eb2116c1872345057e99189031679049e1fc93610685025678b818f1c3d00663a28019012a057427986d518e2049c19a85fa824f025409383e302ba15bc03582e5250e041c6388019023213cc271809702be1024826932706be54f49c281c7045a06020afc09507c605741729287020e31c427784f302be101c1af953d05364a4c830864f07f243ac8998c13072e446c86482c121210e5e83a86890c4612148578f4d212e0d445f2435f812a0574638801909e61b5438687390d4e17ea093c09502ba31c400c84f30daa0cec2fd40ef8516417204ac745012902de3c08fee812b006405b8095024e1d0c1f187f1279a111c3e280ef09be13ac2ce822d8daa0d7c2fd40ef803202dc0af8315099e1e1485d80ef0dc246940b1856f08d2254a093c095003202dc172874307c60fec3f893cd088e1f1409384df09d6167411686b506860d7e94982090c9a164420d9122824f02541f187f10f8a00641d883fd07f602dc172815f0daa1cb411686b50d661cdc1a1850307f215bc09d8157270a071cadf904f057e0b7c32d928f2602060489c80ed1492394c09387e707ad08b61f186d50e1a1d048c18d66812b006405b928702be0c54267870d0e7e1ce439d85af012a1d0c2ce8785217603bc37091a527b6058c201856f257a2aa483284cf062a16743c290bb01de27ac949864f25b2) (ReplayFast.packedGroup 6 0xefc3928ee11e3215a40ae91d90bf923ee47d85b3155e1d24172816127823d346d24aaf8e920b940b087272782369247dc2e50e92159caa98597198605844c9810502ce2abc47d94a4955f1e1424283bf09ba1ef45578b9f0db6099418294049e9b0efca5284ae947b165c51e91c714253d161ed8d009e7340ac279c4f31f713c660f8872704d13c5e35a941a9b730c041c08b91a482221ca1c48078e1602b4aa180231722201a19cc33921a5369688295371a8935f66d292971b72060c6be4eb99d7236d40c48f7a9e1712bc6a4c7271a8b35246a2437fa6fa45741bf4f0989964a3c32d81f89a9335246e181911b093c1685c81c89e0723240c7889e9cff4f040568091113131c673f90d31ebe42a483f839781920e5a234c2c5059241aa05ed1c3017905860b0801918e211a2780c5970e9d11a69f4874908d24a42398c5970e613b96849868921993b8e6f38ee703123e72770c70f0c9a194ca274edb993a15346584dc9849e2aa41ba429d88ca0a74595431d9ffa3b0c18e8fce8d9b1b341594d7b806600c46bd4dbb994a152464e420d841a117a698c255042520e66bd88391b9131266268549189123a678690e1063243ea3b2c2450ec903c611f82451a6252dc825408781e24dcc043442b88561402000c8e9017200046dd446b88d62caa76cd2170e91394616082392999012602480431ca1324e38882f524a643a49e14abb8b164692473c08d11cd277e11984e090e3277c43889df074a0eac5c04aaf95762aba43cc66f10f12f8e6188c93002a2f8a76bd34708113b161d288a09d5f1024974837499f71b7c67d4ea58d920c1421a4e8f8c5a02c2743ce871d1d3a6e1e794c7138d269e06a89a69d17127470e4e898806439a743ce890b6e395a505c6b309fd1cc6398954e8737282c4f1839b138138f64ed86bc9baf0af43a44d4393660f2c4d84ced8dca1b9c4f74bcd99da2e1c1d28bcc96d34c545b447c18f82350a4a4c949207136566f78d9506a6375a46dc14f11b538e611482e09847018c6114c2b9856349a61ac3ad14dd274e1d183a913a52fa661a8be9192d38ce88a910f0b6e4052718c6c126912c064e78b011641255656d8ad112aa2aba6a9c677094534766a985b899b3347466c8a5d8a921514675475794ba1d5c79a4e2ba202402c2db90fa9c3b387481b4e1f84ea00ba70ed1330b6e44da709cf0721b60c7482c4b6b96d61c4c58349fb93f62952634cb67249631a2706cfb51e0e06247024d37895e041452c4d2b9a6e06146954de59bca3b92524ca491e69380674590c121c6422c7068f6e8f331e6472b4c2f985e00545f04dad9bb23b640c78fe0940f36b47628dc303123e1a4f9ca4b13e600545034dff9c323c3c0c48fba9abf37fc44fc89f05820b146af489f913e35926ffc8c90312377e6ef82c1058a38f26efce4105863e32464c8c91dae0b0c7154dad9b5a3abc0c28d849b5b063c0c18dac93f727ec5174dcf87b6071a4fdca0d00c627ea6dec66904ca10d2069c44d08a64482067c0d31fde033c6e040d381a603346f14c179a2a305c68c4db39d6a0b0475e41c1a4820702671c6c917511c1638286e3255a48da5bccc4517f203d459c48958cc2489a008c3fd002104468b18894802304440088b790e4e1d241f68ce309d6265479c918f20c1338e238862f2afe01ec8334cdf802a2c425bcc0110e4e1d241f68af7a5de167256ccfe92a3d2ad651482ed944a27fc00a89ea8223004408884eb0e4e0bb43249292822304440084aa789d656ea501c2eb154d26ae1628894935345c4901498fa616280a3e2c1730f89126e0a2849a930b035c90f495796f2255a4bbc315135100ee04d803a92a304fc95549358cca4d1247ec2391355114622d845090470ef471c47f98da650da32bc657131d1cf64b6917a8e6f16bc4bb434d8d4a0d3230fc6792651145e35285168b0f011c47e457f8d9255da25fc4bf27d9148e3618ce28a3319d4a5f45078de6453a27ac6d52089138e379858686f31b541bc401187f6004226fc1cb279a03f40174475878202c20eacfe5028e3ada08bc04900863a1a008c1d5002211d41ff82ed0e921cf434287f3022d11d60ea83ff002211061f683c11002045a0eac01103aa11d427a844105da1d243288737089511061ff870b09ea1104225447587fe004423a81d507da53c40e384a78b621d2223ac1d5077e4e2a220c51f1aed0bb63a486f10b6236f2173c71b0d8e57da0fac9bf136600544d841d587fe00440fa81d5099e07c406890bb1f723c344a8902a844b1bc4ad041d5aa5e03bc0ea41f587fe00440fa822507da071c09a862f01de44cc8638689227908962d8874912a6147c28c870b0e4a0ed41e083bf0d7a08942388ad8844b4a448f4846926324b120fac01103ab0fb408bc1c30a42072205dc6a92b7101861628060816b330c4c2953a80c3032405d803fa4b60bca008c011036e06d40d78093016a12ec01f86f1267e1fc43a088350182192446a9292807f02d42b084bb099e00440d781b5033e06dc025839912a61d243858725076a0f041df88012332141c01f81750152437c077865b0ca601842f98db3215a045c2429275016e07546094117a1763f5c27182e7138901862fb8447209e52dc85d82df1fae018443e82eb138900fe2b0919910021d24385855f099e024c0d781b5033e)) (q (ReplayFast.packedGroup 6 0x47f4440870309661fea21bc3a50d8219843cd858902ce193421a826516764fd4561410d8dda0434621843706931b0438186d50dda30e425588bd23ae22043fa88110f26455ca01841d0c420d243f785fb10ca2a6c61681fb0c86456221bc6c122a64bd436081e50b4a1e6c2c98589279a05e426484cb0c9a196c3298437185a1a7c8eb8b1b11064fd4114950f0f522a6c16f81fb075a029445840fba75603ea173c0a105ce15ee6698547988a005466742e781420b9c62380a105ce255c66886c1074a1c64440887b0f7e20448fe917500c62e9c654836119de0c8431081fb0da617dca048c790c9a2b0c2c4826510fe32fa247c6c123ad0b9e0b086bf0c7e1bf45bd89371886169433386c906060d8499286610cee164c3bd88831102132c1e788210f7e2c6c1908c59045207ec35a8f0882c31bb4086c307074a4eac1e580fb8c66123a050cbf90af6058407d8bdb0cc20e9436a8315185224bc4958c0509561e9c2a3888311020b9c3d487f5102204343c9940322ae1074310862b0c521fbc2fd951501422a5a07dcbd1074a1b943308677291e03ec3638c02814307ec050416197f62f441d286610cee22845a68bf103ca16944dc8593279a193423f847d09962c245ee93f5086e2a1c0b0950e8af715ec3fe86fd0ccf2dec61c866718851ff61d28bed16da2fdc333c6610956043c2a382e68af715ec5ed85e5874a17922bdc6670af51afe259915325ca1b245c1457b8af61afc5eb46678cce477c1d286bf18291c1e5a986bf8cc219dc07d4667874a07942d289b90b2612f43cd93cd0c9a196c26581750cce1afc98392cb0bc2047403a91da8d7f40bca5281cb2a861e141fe95e50789199e37286a90d7e260c1148b6b0cce28ca37ec3ab074a2dea31fcb9d197e30f41d588628bcb50e443d8bfb228e58422bdc3a516d10ee60538a2082af0fe484c40a782ae1d0c053434b82da48f4aa841eb82da106431b857882af330c6868ca11986029c0ab83e903d60d2c68d862307724b8c5738c1d264e2d6c2bbd4770ffa24d21dcccc30c46178c05387371a161c1c67c84b3178224cc60e434b83d6330c0ab86c10aee2e7c3819327168a475c4418881108620446608bf32aba18141a583b88aef4c94440881119822fcc3118cee83d7029c0ab873707d21bbca4a83eb03d633121f5d2d91dbe107a0f5c661173e4c9443d91fd196e32b425985750c822e7c0f58bf282af0c44662815707d630fc3308cc30d8232dc20cc71710f647f40b685790aee1914352843487d70e9461f415782ae33121bec7fd0d150a6e3eb86810c3d055e05385af132e055c6288c3117aa1bb466187690d824a3462088810cea188c479881109a20d2c37e4157874a029c2d7866102ae265c66186c10e2e220443d91750ed20a6c1f58bf3060e1b041d2837d03b633021bec6c106f60df443a863f02ce226432693f515ca4ef456843b9995a4ef4660429b874a1b0438b887b22ea292a0abc1570bca055c2bd815710e2029c20c83b9198634345d48cdb02da0a6a20cc9970832179660e85e5198515eea868c4a88331064215d50d1751106647d85af239210641f587f11986343467087190cea15ec440441991f61c6444083e30fe2330c5a28d0d0af633820abccc5187e21c44aa8cc30d821c6443d91fd1102265c0ab816d05362ec45b886df096652641839526853721ec8ba91fd23924cb20abc8710d821c6444088110f7e029c0ab8bb7182225dc1b08cef2aba0c8c3108d090b3a042414d86d3085610625acc16d182125560538cc30b5e0f8c3f88b9f12aa19d46604955932e47244aa4b458cf219d45ac49978e061c246304955998a4c944408cc10af72044362862319de1344603437f879a0dfa053c0a71441087610e857a83d71bb40f543bb88521412053c0a7198d0ee647d8718814f3b1c67187491d7234b41dc83e507b6330c68083bb02ee0ee468081670546126433b85992c0a025c4aa899709462d1463f80a708ee301c1e78d2922a1265eb028309132e2d3c64382eb014a30441e78ddd08022eb431091dd25213b1e671874908eb0f6c23a4eb999c6006c3a44eb188fe11f4ae8802e9d1f05eca50914c9b4b1b2496b4ce399c630fa6bbc7ef09f24d3a428c16d10a218fc2514cfb860a1b1410ec7090439338e6638cc3192300545f94a4b96661f745f94a3d8cc21b04519c677291d230e0a7844f118527ce1d2943891f71b1c67148638d92109a14cc685053117f64318eb882af00640ab43bb8db633ea0b0c26503f645620abc5670e92055c5258161076a330c0ab89f282c328cc33b8a3d0579055e3a48157077605842b4c3db076a45920b0c3bb02ae159c3a482e502c213bc78c872707b6240a1ddc16105ca159c3a481570ad20eec08283db076a0a8ca5287848ad30b942b38749278213bc0ab817b0bf911d6971801a82af159c3a482e502c215a41cc88fb02ae11d411641578e92159c2b4839911f61cc417281610b66055a557caaf030e062c7634aaf9d6206447c448fb8e9215a41cc82bd0e92159c2cb84ef05ca4f042fec1610b663c2a2b4c8fb0ad216cc2fe447588ea3a3a403cfb10a06403a2fec74902c20b942b381570bfa3244aa18d77045917f655984751e31055e36784ef0e4e09a4aa1880702ae07122b4c5670e921b3c172928702c2165c398954f0782) (q (ReplayFast.packedGroup 6 0xeee681836118190d26a1692b482b70ee43a2815a84cf1a54407423b87b616947474199a71e4ddc9b58ab082b70ee405085c702b64c9c7a28d2d02ce06641dd8610833306646a98cd30ff633420ccc199197a0eb455c4199997e32f438383af18de2ae438d925f25e1056e1dc80a10b8e0f6c0f2819904ce08ec91282691232056c76b423b83ca0f6c2e3826707320fec1a48cb1075e18449cd830119662e6c6368ab717de029411d4349873207941ed96331de20d242058cd319a24a2c63c440b8dca12cc33b91f9104a223490491e318ed099e05780b11002008c03a942284770d846da857f1b4106661dc80a10b8e0f6c0b3817302ee05ec11d94b104ce258c017840b03320eee65983ad156d099e0b382671aa61e6c669426787b652c42e3938102f605dc0b981e504ce0ebc25186e50cee0eec39785c311221e1441096172332465403d80670812084c01782e90d1a18843fc44a39a32245457143bb82e60f6ca588177279a00bc37286771a8a1cbcb0b94c1233246543ea8891039601ec204827d253e208416a86b5264212fa133c17b069108ee050817b02ce0ee42e383db07320ff41c5823b036e099c6558199196212dc4c094450ebd099e1a4879b104e0eec131c68305c508ee050838b07fa0e641dc85c7270205ec0b383db03ca099c2518cab033232c425b875f0476133c131423b8c22505411d475f9a0e2994642423b996608ec65744a386921e6c4139415077725c4251426781420f6c1dc81e5279a0e642e3938102f605dc0b98167005e102c0cc83bb04c7539c2cf84ae833332ac65883af196632d438d88811022220c41088090d8219dc36d8b9b18da25844ae8ab72432029435084b903321eac3af88f503ba098c13395fa8c230ebc659871b11061ea45978c6d25e22ada1ddc3db03ca4f341fe817b02ee05cc2e383bb0ffa0e2c0b3879b104e504c36994b7098200bc3088dc6904f4284251c4a319a51e6e3cd87fb0d922e8a3fec3990691184630887f8869332f41a48cbe8ff71b043cdc4b322a6486463c43bb83ca0f6c3ea93cd02ee05cc36984c1005e1e6c1dd47d5a982466403a95be8f37173ca528b948b8f0f6c0f292e3076645f43d385c72782324a2e3c1e507b64b8c1d987a726ba45f43cd85c30b8e05dc05687852c2e46649c3806708521f123d3c2fd28c91e6e0f2879b07b64d748be93cd0f8a1ad41d994b122fe4b8c3d387fd0faa1fec6588cb5104e2d2c6068bb319fe188c49d4827965e1b046998bee8f370f6c8be81e5076645fc971879b0ffb585c2cf87a70f091e6e0f283db26ba45f49e687c50d6a0c040b383b3296245fc97187a70faa1fec93d89710f3612cc3fe847728aa4adc41488271056210c44288632a422fec43294770d8a2be2432cbcb0d92349a431cbc7264a34923fec4b324f631cc2f18bdd18ea188c4998b888f3725c43cd86630ffa2fc4598821f1976188c99988f31a311ff66878d131772556468847fba95a105c8ce47d58d761abc87484d5297240bc1dd47a7aa864f0403a8f048f3732346478b8d164e2f8433086e50756369210ec47711be0e8410e4793874233da266c7d909991dee23b8c2c8e0b018c5f846fd9562005454246ed957e005454346e98bc61c1235fd2af2ab902861dc8747014119ee00a8b6c843b1a5410e427b84f638e2333d24918d1190e0b68fb08c7f0e741d08a7e8bcb0ff42e987848b131b0437d454b82aa506a2a3c6c70d82313210ec6a10d361a8c10e44ab962e00545b1443198ea00545ee42e780c62c620b0ccd1261232a206bcb3b166e005458440a187721d1406b8cb501ae151c06b80a102c108ee33086e30cf632c44b0895d0d82188c38c8c5d295223cc44188810472210c41088110c06143c461955c82c305846208c530d8251bc8eb416182c20e94a37943882c333f400a8c0881af058466981610142311c1d2866121421c0c666897912ea334437486c10c46317438b88831102210c410881109a21814301868b2aba1bec1828307047610c406b854b2a29058625580a102c2428417383a5169a0d263728a3d1975058605083b902c21b946218937147a1bf437a8bd10692162425e87608af71d449bb4161874a1b9451e816117ed109e9338cc885cf30f48e38c2c81430ee4050842705ce341c62b8cf50cc20e9468286c108310b9e2a38c3b074a2fbc65583cb0dce05b41734427996a109c2a3cc55181a0054681442798760e942a3857b0d8e109c5f7457ba4d6335a2a3c661074a228433b879b0b12059c0ba84730cb6151c9b5888310f645d49d58967161a2a2c1ef8eb105ea50522a3cc81002a2f7a07dc3cb0dce03ea050c0a1077112ae9268cce85cf198433b91ed2382223434c94ce81f70c1c1d280fa81430b9c66982e7188e0b9c05085e5078e58841d283df0956151c6758b410cc21b043ea44ab860e12ac8c38d168a8f0e941e3879b02ce4c34920888713e512ae36083a526ee0c1c37683a510f612ac8ba83ef8fba2d5a173c0a107be0f1c1f7854707be0f1c17391a70af518ce360869e8af71b941e391eb111a1d448eb86c118850fbe5fc82e70cc238c45eb42e78dca04361d2866123da2284446875107dd028605082e7021a15ea21bd543039504360868c47021a33440318ca90dda0c1c36083a50e3212ac43d91750fba10dc65f44ab90f6) (ReplayFast.packedGroup 6 0xec41f46d78dae4bf437885b12b7e01e436895b68ec75304a65853a8e533fec776818f1bdd13b622c87148927011c0218e5e86ab3e7477381831fe904c6091812127161ca2087c0f125fa1bc42d8810f132a1d141f187430432078c20383ff02622be41aa84c325de06743b14355a9d203c497e859b06aa067c2708233296226221aac0f125fa124c0d284e1046208cc9f3890706a9124e07886f10b620734484849d06ab3824249413181e216c41f183ff03c64bf410c87430e8a26540878131033a530497784ed0a1a150c1aa9585114113b61f183ff01e216c43a2874325fa08640f18131033a2bda246cba316f62be45b6848d174104c607884bb0de216c43a086550c92547c098853b106a0e3c08386af29550d566618bbf29522f02087c3f701e24bf437885b10dae1d0432a86530e8a1d0c202840707fe13b40ce94c1034a575c1c9840b06aa166c86890f11dfa429c73e8fad021e0b1466e836116150d5607886d725fa1bc42d887410caa0e4c205877b21a21434a9788e921e2429c73e9075058a0d841aa477b95ee03c23bbcee521a913b61ff840501e216c43a187450de21d0432a86490dae13b41c786af0d7614ec41a854108c6474a276c1e301e216c497e82190dae1bc4205813129d213b42cd84c30ec716ac2a0874fa636041a276d0d121e23d7477e8351021e2fb2098c6f10b621d0432986d725fa1c3425d951f0a76118c221802724da030427681cd02621f62286c4bb0a1a1402372d4b51cd519ee7d78eff031237f20acc4fb02b1191e0c48efc801739cc7a8800b20dd05660ac929c89833b746ed81891f2507be15c82b303de1304a1945e79c3a1c9c8064589a0561c9c80342d98b6a127481590310a920b6223cc8e11fe90eae41b85bc82d3212444640f1875616240b4847901e21d0c25885b50b6616d424e91330e4e43f42f386470b7a51ac4184647830e064c0c88fbb1c323c3c9e080752331179e0738bb5073a315a078c3ab01e2162623c8cb0875705a43a380a681e311e45cd85b501e2159c23c8169075630ec76d839d0ae612c4ad345738b6a1272078c47901e212c624a8c6c81e316d40b4849d0b2e264c25e95e10d9e11e42c485e707fe0fec1fe83ed0ae615442a98e33090a431496594c101e24b0477984b1205643847b692d10f062542320cbab1882018c5b94637814a38522f3c5970b1215cc89645898b2e1d3c39881a3265515ce2cb83ff090a529479c403f807e02e223cc1690e8605a423c8573174e006c8ef8b7a8ae7171c23c81690b121b142f386e50dbe12cc2b98c47117a0e7441645e78d8a1b94073458999a2006c4128c4288f305a423c83ab0b8e179c2a485b50c6e264c2cb84bd2bc216245aa863b886230b22c4c49d18f22b0c3de85888c6f32fc5aa8c6e8bcf16d465d8c751326165c25e849d05b22afcaf08589814a385a23cc3ab08f22e9c5d1867b16f515167889031031e386a23cc5c708f205a2268c5451b7511e623c8c7918ea31ac362810f228111e62da849d0ace11e424a84d12c22490c4498ca50ea654e2268cc4714ba0e7487c44798b6a127439384950b6a159c23c8dbb22590eae00d816982d22e6c0b483ab1749121e87e85b720190eae0b483ab0eed0cb68c5832d10da18dc32343ab82b60eac5d0886517450eae1f187f10b5e2e8c5ce86df0d82152433084b323ae0cb44408621102a18ea0b4c77702d2056c65983ab19624ddc4418821090e32ac65883ab26ee22143a9887b23fa220c404884118d9121e65883e30b5e1fc4657862314f231b223cc545110d05a63bb816902b6333c23c8cbd05e231da23cc3e30b5e1cdc3f88c451996333c38483050cea188c36284d110ae0d3653c8c7682d31ddc0b4815b264a21ec8fe83ab0d9200641a685b50b3a230c0f5877b109d0d361f185af0fe24c9444087f5120a2044364834d0a923394a548bf4869b19849928883104220241d5896f194a31d416c8cc9188622c453c8abf0c42179c5c98207083a10a42439123113105a639b815b0b6a167439b932510f647f44408811102a1b243818019118612cc937884f29ae31d4320847902d21b7c2a485890dfe1d8ca54862906d20d32461c5b5093a31bc65d84950a9244b23bbc34102b507061e681c10eed20961ce8824917b311ca6c8cbe916309940528ea50916059c44cc4731131228624e898a910f347448247dd96ea2bfc3ee8b8290eb31945768b63184e4b24690487189662532432c5492951102e1d5839d16024c54632840b1881218e3628ce48fbb0e945c887dc87031b6c1c0485187422122372c6e50a9212cc95f886b0df620c42dc845b0dfe188c37284b3257e20c42dd81d10cee58446a992b72b8a223c0b48479102a0d323e9c3a5186912c63938e16864f12c41934381874e0994182816d0fa60e021bfcb8306fe05b45dd44ab89562c82416c16d19f5209e360866108310dfe5c18bc915fe0e941bf4825860a214231fc80f0c7e2e12407c3a7073a0eac55247fd9122223482988928ff70ff485747f9858a02da3cdc6490bed1de61ed8e8e87df317c1f78c188ebf02bc41680b08e373fbc7cc81851bc51c1e7fe95311ddd1a367778ffd031e37c2308d411030e064c6cf45c787721d1c0ad457f9bce1de47fa4577838e530478c438583e20e1493a44a38c4615da205c6c52c4d)))) (q (q (ReplayFast.packedGroup 6 0x63c71741bf8bce16dc881409d839a04dc04e802e829306fc75d814920110c1602380431cc106fe0a681451df505c697f900682b3574c7d5400581e2169c00281590372068c2ce8e092b2212740b88323006d05c607885a70b3212ec2ce87230e161274ac880051c1205640d981a30372532c8ca919901ee102403d817108ea12640bb9347259e1ad42078fe90b823f5c5b64171893a38244c48b6d1fae470cb074159800a03c42d3810f02b216742cc8e092b221274aa1870b0e461c7c25d830507ee0f7c1ed83f5037e0fcc42083690d4e532c3af84f911921bcc2978687125a513c03b807511aa08c408e8243063e00a481381710b9207440c38fb71f7a1f347d0430582b2550c07885a7093a56440028e090b3a043c18281c329822102182c5a70b3a1c7c39195910609056600280f10b4e16742cc8e092b22127438587230e3e04540d481ad080a101c0c494af00521204379815889032db421c8fd686d3330c5e18b71002a2e020c4c369031110ce6448f2886d33b44467818b0f0104460878748800b564400281b903460444191d3c10f4e4e02088c0f10b4e16742cc95910e3e0014391870b0222466427c807d003603c425d8dd10de6474a16bc39d074e2a0a088c0f10b4e06e40d181b703660b5c24e8847006e006c08787bd20ea1b6c20180f10a16262426e800b073a1c4c17a861702210b5e087849d0812465401b80f109761c2c00d89891ba2002c37994bb05b900de28693231ae1001607885a70b3212ec2ce871f0e16564400283f5080e00dcaa180e3038602b44818533212900de002840707ea03c42d385990976167438f87230e161274ac8810f04d20454a6094cb038603743fb861900160bd416b80bf05ee00dc297926d0902197201bc4bb058e0b4c240802d097d0016002954301e2169c2cc84bb0b3a1c7c391870b093a56440878037060a10241ef83db037e002c42084f90ebe2324379852f0d0e513c03b807511aa08c408e8029204e05c418f81871e42390c7d08f97072e3e3a18fd0cd1eb2428c4038e78801741d43de800b09b90c162d385990976167438581ad03c655b49c18903011e22ec048810ba4fa197435e86f30d0d00de1f984051141001607885a70b3a1c8cac8810f000a150c29094cb04d206ac0d684050036127401b839d117a137493e82b30b123b4201bc49d0982062483a87bd0d8a1b6c34486fb26ae21aa002c0f10b4e167400d80f10b4e1674ac88305093a043c0028115081241d43de84dd07be002e36d839d0e26304a002c0f10b4e1674ac8871f0b3212ec18287230e16127408781ab035206b408584f9000a0e7426e88bd24fa232415984250de63f5c6208bd5179e2f6c3f38bd2800b078408e80f9005206b40d481ab0e16169c24e8005130a14a449682c7273a0a1c93e823311c20c7c7a5844900162264122814f110e00dc0188df48017432c157800b1b0e154c58e431f91c2090c3bb8899029e361c58e8deb0aa2221a095c3510255042e07885a7093a142c085839d09ba0c7c76884332bfe1dfa085c49d1dc635ec2608189130a091483a84dd06d20d84085816d17e10c1624e810f06ba0fcc2028269022a042495090750f7a217c36286db09ba0e74182832326ae1eea193ce97031e3642089c3a7073a0c9c54e8aa302262a7a470d0cf1eb639ec1cb907a91a306146fc48c9a36e38f2461c7270e9122f61ce83a7153522c640082f50fe522860e1852b0a6633cc35e8903117602b2219c39d084a10cc7eb8b04886710cc2128ddf03162322219c8a1058a10cc76683171dd122864508319062e388a450ce3f0316389a44cce771eae0e5c83b4887a99a3944427c2c51cc11dfea5b82dc8b1310947eb8d5f160906267d48ef9031237da085cea71e3a3eac08584591281143677c850d0b111dd675f8f312036216481487750efd21063fc88409073062c75b47758eea3d2208ac839022a061c0c98da6907337dc7d481850b1104462bf89651072063c74b8e2902222542424c2570425210697f8588906f3bec0c78df8900f0e5c83c460b8c161a1a3fcc7f9030e064475547f99f02062c75f47e78ffa48da30cd22529c20e4a286c18f1bed10ae5578806821f1d143a1810f0a1a03c4215899525fa2be45d187e716ee18645d747e7919a475c44188431742148ca3b8b6e8fbb1f745e4410f81e20f8c3a187450a1a043c2d096008daf2cfc58b80631641043e078810f0e8a0f8c28686d7026e16c437881310e86265497e859b108206bc24e87e7182640ac7868485032202349c08dbf21f51f9e3f3838527024f041d987a68fcf102c4c4823309c20ff43c143858f0a0e143cc83fd0ff1143607886f10b620f8c3a086490e8626542868779106e0ff41e287e71cfe0aac41fc8d513211f9e97781750b6212ec37887410e1a1f9c3698802906f03c42d8850d07c64bbc087883727021e9c73f483781e216c428692fd07c608649779199021e3512286c0f1021e16c41f192fd04321d144ca8837107e21048cc80110a1921061f180f10de216c488381c9298224240f8483f81e216c41f192fd04321bc441f91990f0a023448481cb026e060493f87a7278120fe07885b1220e530455948378e861d142ce482d89764734acd48258da637423c1d07d21e20b2473e477b9c9a40041648fd8888b111402f88d10a0e) (ReplayFast.packedGroup 6 0x406a15dc45908a64072156c7f30391083622c861681170fcc67981c9011602b201dc159298203c409a8137013a0a1c08787490b9e16d404880050a1600ec1fd83fd07da03441ac81af030203ac24d85db055a07b42128615291212b42cf84cf041a35fc2a884eb057610da2a8cd7f1c76154215dc4eb0c720aea0f6d35503da0b7230ac1d70d0e167c25d85370d62583a2edc099121510de31c90292036115421b4551886e011c0218e5c8a6b3fb437c8ff28a431a2470345059ac6389c0c78e4a89d73c0c29a449b89364dec30c443781a21d7438a878f03ba40ca0ebc6f303ae14da1acd4c1140d0d561018080857713b43449034853f08cc118802500ee030201dc159298203c409a804d013a043c3a485cf012209a40d88eaf1cb200ec379843d081e075e25d859e8077056404e80f1026a0244a60826903623abc17d8137030202643d381af03ae00ec4c4810f053e117c69e868705760aa48c0429f812202740788159026a530413481b11d5e04dc0c08099035e075c01d810f0e92173c34382bb053e1ac435b840e857719bc15d4159813a043c3a485cf01220014078815906fe0d541ac83ed086d12fe731877486ab0fd4071835486ff14e402886f30e2653d21acc09106b210241ef83c702b203c4002810f0e92173c29c8051085e12fc4c48713036a08cc36c837f18e112fe0488159000a53d21acc159000a02441f98cf32782071a0acc0f1000a024408787490b9e14e40ac83ed06b2071a0acc10f0e92173c00280f10a7205641acc7d902c2167a0acc15907e60fd41ef83c701e20014048810f0e92173c29c842f0b6a09a40e2846d0db21bcc1ac837f979a102c8f6837f1122210c4258c41074a2f121acc26901e20d641c3446da44604c21acc59f0a16133c27c8359023a00ac01193d708850d6603e835882b303c40028091021e1d242e7853900a202749c281c70f4e1484358815906ab0bd4adf41598f4e43a492993c32b7d027608787490b9e024400280f10a160f1404e813729820e740a4846d1002400c0e4817107be0fd41f9835502b2167c400885b0b6a133c05880af00ee0094109822b060a12fc2768daf048209144f28eca82b3056480444bf806600d4765446d81220f1404e94c1000a3512222c4bb10490e7631f880f0fa50a3e6c38b610df245dc111409d821e1d242e78091000a03c429c8051013a20040e281050fb21c4c03c81ef8de6110a04ec09d021e1d242e78091000a07bc08787490b9e001407883c501220a3c37981311a890a3e0788539078a0a3ca738d44851f09a4091812100fa4aa20f7c0f10a720f1491186f303de06d4147826886b3034403d813b0c6208c46b98358870f40244688faa86b30d640ee878f103a155422c855086b336dc1b78ff5201e46b40189388851f0b5c1ac8a6b004e008c147435980f201dc25f844285af00b4014828f888601f408e41ef8a7207143ec8161a4461bcc90e844300fa466204ec10f0e9200140489385038e060407b859f243a03c2048c09d021e175c3a4871f0e460ffc1fb80f101221662085c161188d024638584bb2ada4e0cb0680250046023c048916b0626042a04ec10f0bae1d2400d809c82271bcc56c409d813a0674459810f0bae1d2438f81e3000a03c408981ef051e11b49fc428fa32614e20f7c4bb277e50d42824113813a0674459810f0bae1d2438f87230e160ffc20381e303c20014078811322d243a404c95412c1e1acc379801f0b32043c3a4871f0e4603c40f78aa71d9109b60058e0883df14e428281ef0419044e2eb859901e2043c2eb83f70e921c7c04e819f0226101c16e89890e461c2c25d89471ba1044e04e8989021e175c3a487230e3e07840898aa72739044e04e8989033a067c0b3810f0bae1d2438f87230e160ffc2038405000a03c429c828f016a0d64638877f02260b5c1d08b7d16fe09b45c3435984661bcc30a8444851f03c4002840507ee02740ce8989033e22cc08785d70e921c7c391870b07fe101c25d85051ba2251c638877f06b20a3c2f98d6686b30da453d83a715410a3e3bf8e13051e444424a8a70813b02742eb859885af29bc53a8a7d00c629b2089c3a705ae0e74ac68112813b0e1c1fb8005294203c409b94c1021e175c3a4871f0e461c2c1ff8407097602742f785db09d620bc35e878107262ffc1ac478193b61e0204ec10f0bae1d2400d85d703c60ffc0878749070e530438f80f109761414a1a83f7000a0274aff87808f7722f4704409d8bae0ffc0878749070e530438f80f1097614140d283f7000a5284203867b0f7645a49298275085202723ddc77f1c190e1e2eb83870b311dfe43e83a1074e2e5a1c3c00507ee07341ff81e30efe48941c383928eff043c2eb87490e460fdc00283ff03c6101c0e6877f22d249f4915477f8efe175c00283ff0bb6532c3c0cdff1c1222f433d477f81e2001408785d70e9212ec38f85390a761bcc3bf84f906491dfe07884bb0a761bcc8e685388aa7154c53347779aae2cf40c592c68e27023429046199ff6051c0a58ec0890335a42408e548c2f114c22d9128889f113c22a911e8bcf10940f691e48b9321646c6818f1e4d170622a845d224d162647090a48aa729a40c88d5c8aa3115487a4529906e4022290c9891d0604dc0c0450d808a010c71b44c1a0023e9c0c18ef48903)) (q (ReplayFast.packedGroup 6 0x3c2a0f7c1030122000400281ef29963c2a0f7c09100021c9c20481b101e204b400285390fb2040c6a294e7233212ec03e81ef0ec504b608180010e4e024400283db10be10249508f0a820700043938091000a03c408183f5025a22c401d412d81c604b2081c00101220014078801b02060fcc0634103841a0244000872700360014204825729ea083407880010e46006c38f870b0fb2400c69c8103098e1af437988cb041a000400d87d91a724a4212bc3df299600043a387270122043c12b425d837e16dc0c38fc0841b024400280f1041a14e4000801b06fe0d1c192420d800208341ef80910e4e006c3a3810f2982095e0d8825384da05c2106c0f10122000400d8005018f550c01dc1cb039204dc80140018122001408780f10e92173c01d83db279a00041068137026a031c1fe80e30932240c082808d26ba3964017843b236108361ed93cd03964e1440083b326ba126435a8e8283f31be4ac541d7841a170489884572249031e1ed80c702b30fec679812da782240a063c3db08120ecc40093810391002630688d4800300ec048800507b64f34388810f0e92173c078815900020ff41298499042645ac9ae827705ea0aa43e291b1082e10fc167400182b200ec1ed8377021e1d242e785b501220014078850b01a2031c20483b3296e0004a60846d1b9e1bcca739199099e13e403e807b027618c4256805300120dbc8d6874d0e2a1f847fd8fdf202606ec7f64009895a07743c587910efa1f8409480091c763f5c0968f531e8206ec7b040539bd625aa000c03b02b2031c08787490b9e0244002800100a5031e1fd825509325174109405387b603c42da80d106ee142c204849b076652dc06384ad0006231c1b791ad0e9a1df43f0805303ae231c0688b3d1a5e172434483d083af108c7f581bb1ff1000e24d81dd0f161df4001812906b23f5c09684f6825307743c781d70eb9000e0198031000604a46b641d7808e011479d8f471e861be493140c781e217cc282859e813b172475b407180a636cc16088591e59014e79288591d690026029800908b243747b38951221500060ac803b07b603c404881350002102424c8eaf1a61000601d83db01e20564048810f0e9216d42e7809d035e179c06880050e220ddc28583fb0712126c0fc80c703ae12b404288c7235a001c3ae922d0ede1f8c40f903304ba156437c8e4b00e20002042c4ad018e126c06881dd0f161e3c3c8876d04ae1d7422988f111fe02142404257806600c46c241d781e2075c2f982570c6217c49c9859e83f303c40fc852c84bb381c7f181bb1ffd07e6369859e813b03441ed837722fa0a040808d7d1a6252dc1098849093617f411a809d118e46b47bb80472bce06ea0acc03b07b6043c3a4800501e205641fe885f03f25304236811d0d6a01ec03a929f25d60bfa0fcc09102b20ff413480f1000a00ec1ed93cd093205dc733810f0e92173c0fc91b1081e4a7c1c792eb0d521bcc5b0864f22ee17da0fcc09102b20ff413480f100760f6c42f8499000a4f340bb802f1fd2104421d917706ea1abc2fd4159800a03c4087874902b207e4a6094e7233211b427c84fb00fa01ec37986310bf507e601d815902ee024400283db279a03c408787490b9e07e41fd8cf3093209740e58e830d6a4a7c0604375871e193c2fc425d821e001404887490b9e00ec0ac81f907f60f6c281838f01e212640bb81730c9e04d49e6802f1cce0974208840f0d5226f212ec10f000a02443a485cf007605640fc83fb07b6140c1c780f10c9e04d41ba825d0bf1140e087800501221d242e7803b02b207e41fd80f1026a0dd412e83db02e605dc9e68499005e1abc8d884110bf507e60bb83db01e21c44204838b071207e490e859e86b3116c22c8e0706b2254439443d19c0e350479b408b903a1d740228f331d22022c797423f893621cc06881dd0f161e3c3be850307a208fc2e48ed287a303443ae83d1008a172474945058976268c9114503841a108c27b895110b23baa27bc35908ba3daa1e8c81d0eba01141ac86891ed63a640458f6486b336640c78e9c853b0a7430988d483f303c409a81af01d60d641e881f908d63572003cfe51c923fb429a8043000d07e60fc859e86b306bc07580f1026a126c43980d1279a16d428581dd0f161e3c3c8876d07a2167c26784f70a5a07e42358359046a2c921acc49b01a20d64029845311e2108c47f89ab090107e60fc842909bd120624085050b523a32229c45b08b244ea1e8c5db01e10d6640e875d0aaa010c24042ad85ba07e426f8fe9082e0b3a11fc23f1c5a09143cf4159812200140ac803a813b077404e878b0fc206ee160834f07a105661ed8359038d027604e8d75030a3a8204ec18f03063672045c4d30aa900ee048800501e202740ac81370076400c04583f505ea0ab2045c0f102b204dc01d90032982027408787490b9e16d404880050a16022c24d8615055610241ef81bb084a1a9c0b8859f099e18642f984ad0eee0774229878f08b62074281855500663c4a30cc55101e1185e41c8f7882e31fe40b8461581e20014048809d02b2013409b803b200610dc1f686150b3e19bc9428429056a09e40174615821e1d242e7815901e253042edc59f0aa312ec9284503903a1d742aa804700863992229caaf0a063ec221bd54303910aee15d902908aa) (q (ReplayFast.packedGroup 6 0x1d1c3bc83c5050e22e42da84c30e1e043c2ff86f3129e14dc8919557087a07a413a811701d635fc0408235044e080c06f82bb0c7204ac3ac8ebd1f963fdc3ca8d6e81bf35fc27581dd01be42d48598455217904ae353849b057604844778fd51f8a22b411b41218c72391a08bc6a709360a1c28582ab05623b3c8d4865d055a182c357824303ae037c0ee80070026405a06fc78d0f1e1e543ae80470086124c72d8d6f1c49004e31c8e47000d00060008013021e037c1ff8dd681f31aa4356853a81df37ec3238fac81bf079400940cf8a72014437994151d05024613981ed056d00ee36d80298dc63082009c001021e03c40098029019e03e406f822d01224e2c01d87488123037c07294c123264c1408e8023098e02ac048853c81bf530406f83ed01de070a06fd4c1022e037c8c99305094a04740918467098e14f435484fe822f53041f681c281f3000401480cf021e03e40f88ab310020f043a440f9819e004c000802903e20394559810f01e20fb40e481c30a5614cc3a4870b07820ed439090950155033e014800101e2169c067822d15665304a7a40cf81e2169c0148d6b000203c42d3802903e202561f684368053004c0149199260a00a48cc80f129ce5294a6080010b4e4bec29c924502c100a600080290026156c3c240918d5200fea30874880670d441b6402980521274009402987da004c00080f10b4e17649e68029298211b4a7380f7270a14e435486f3248a0b5c017402987da03c42d380130bb2156c1fd83fd000202dc346824500520a1c1d989890fb2033c01980df035e46cc29c4033a4ea137c3cc8083058a00fa014c0f10002004c2ec80290ab60ff405b83fb0d1a091440d849b07da169c3a3839902ce0f14388838902ee00cc29c81af018a02442378385012a371c37988d5094102560008799002611bc310837724ea02dc07885a7279a124408784a91cce07a404a8dad165600248f280f915f20d845b189711ee103e658b8b0f15e60d245834095848a0d3ca0f81bb0f421f92048c0f10b4e14e40d785b50a1602542a281170df211740fc9263118d00ce07885a708c214b40e580df094100a607880130ab600041fe83fb0d1a176424d85a70d521ab429d840f026e06bc01483b30fb2060404c809b260e031423086ab0d5202dc12285b52762229c01940298e8e0f140bb838b07fa043c009855b0bb200041fd868d09360fb436986ad01e2169c354853b035e03142078461016e09142da80290067025428594531afe15143cc804303f100a635686a90a7606bc09b840f0d5e1aac2f8829d0bd20ab2009c013012200040878dd680270ff404880010066004c3c2932b045a043c8ca840907be0f6c13640138066024408780f1002600a44a994a502ba1d2408e83ed0e1603e48d5857681a73ecc018d015030a380a014c013298200cc06880910002043c078874907f60fb438587210e4a0f041da8029097613fc069857728d21c6c0e18245027a14bca348757024238cc0ac80310b6e13ca018cf851b82409479a8031025505667df81459c360614818413d8976530427e91b70a7a4a7445d8313068e01d40fb941501810486661836906c22a3c6088c1f07022f52069d199131201ec10984450de64742014c70b01e20484091802900f6084c8f4812300f601f44578630802700cc06880910002043c07881f1090a05144a9874907f60fb438583c1076a004c25d84af0a3e3742009c0b70d1a09140f8898924ea03c428586d12636084c69b81b30a3a04f452480d31b020d442268012828b0244000810f01e21d24a79810f01221d241e083ed07f600cc00080b70d1a091424d848503e20344078850b0a8a051470e85b7036e06cc06994b7020505166618d0d12fa25fc27640338122000408780331bad00ee316875e806700ec048810f01e200cc2208748806700ec0488001021e03c41fd83ed028a15a41e088010392070c298852b2982485c9ff849b0e0e02d41228e331906045c019414581220442019ce87058a00cc037c5b71e22060c7df40339d8640c40378033289100ee0488001021e1d2415e8091021e1d2438580f127b20fec1f683c1076a1c8440081052006239c01d807900ee46ac00080f1021e02443a484c7242e02d4862813713121c2c02f86f30c6208bc4a4868907a5024604880f10b4e00042f0855d271612ba048c0f10b4e00042f0855d271602440a283fd156505162d385e10ac615942b680ed87ea4f3472c40c7808a1e2c3c7877d1b8a1d72048c0f10b4e00042f0855d2716296407885a7000217842ae938b0b6a142c04880c707be0f6c1f981b1036a400c09e86a701da05140ee878b0efa537c10d8f5c828b262489c92b9020504b61cb8e4c8207395c7f08f351ffa0e5c7f740c7812203c42d3840902b200ec06c93c0812303c42d383ed0122031a069cf35063a3ff47618363202902461d9938080173b3c08b84e5000a07743c6878f0f2a1d7406984f104024172002c14b028a5492000d0ab00020244081800500160fd42bb8727025a3514a6080f7240104b600080910206001400583f50aee4f3439380f1093205dc7338d4923321d8c23a86b5253e4d1a005c10300021d1c3938091000a043c09681ef1e3215dc08a94cb07be06fc0058368837f06fc12e8f87031a370a0f7c1030002024400281ef232a) (ReplayFast.packedGroup 6 0x12ec098405980ba01646da405d830e064c6d04059831a3dea024c2c1109d00e68658899213900ce83b909d058639da005c4872205002648392b8800f374c76a818f1fb100167f38fd9025a3caa000c10f01e200042d68003000a02a4aed8007080e0ff400494e71e021d22004c99f0f0a0bf47704007800203c400280a90c9a576c00185ad021e001c0ce81e107fe1d248a2872b01f253ac05d4007800203c400280a90c9a576c001810f0012001ca52800b0f0a45143688ee0801703c400080052bb652942d684c3078257842574007815211fc32d85ad093a577caed84c31c3a02d47808ed90d9e0fb4a6087d5259614e40678346800b03c400085ad000a001c00583f5080e0ff40e394c104d1002e00080f1000e47ec002800b07fe494c1fb84050b5a1de4329865b0006127408787490b2e53a433d87bb1c1a1dfc17181a5117a0622005c007000a000c087800b29963c643a4400b81e200042d68779000e000c24e8005021e00242cb8727022a06fc05a4007800e000400181e10012165c005862f154e4a42005c0010012165c0788007033a16b438f8723098614ec29c86f3278d001e00080f1001200142d6859729ce001c6a2400980060442003c003021e230a002c00101e2001c07080052c1a001e00180f1000216b408787490b2e550c00480070da24f040024009a982539c0e24007800203c4001810f0e92550c39385ad0ef2001c0e4849d07be094a003c0010006043c3a480f10b5a1de458195430e3e1c8c39381750ab64f04191807701860bf467981b107be276c24d85cd046209b470040059dc247ea001c0f1000222e42d684c30e1e07943bc8747000646fcaed864d0ca6539c0048005000e158c2b280ed00161e1484c83ed279a081c265400b83ca03c400085ad0e1e1de43a38003237e193432988b92bb6539c00480052a8653bc0e584cb07da4a12003c5e10a761fac29c400580021c3c07881e50b5a1de43a38003237e193432988b92bb6539c00481750992013409a81af0362132c0f480070ac617649e595131cb2001484c80eb06a9001607891bf0ca61c3c0f285ad0ef2193445c95db29ce00242da8ee1064633cc155828701e2576ca7381670016001402e81d5006638840308ebc8067051c7fe400b81e2576ca738ecf0d4e0a1c0b385ad00161a9c80c80491b5e1d643ca81ff1fa100261e2958f0f09001e00080f10b5a000c02684cb2bb622e4a7391bf0e8e1de40f285e10ab61e142f283c5040e4262001c00101e222e42d684c30b9e002429d85390de6000ca73812300fa21ba001c0f10a16043c00085ad0b6a22e40f285cf0ba60024261853b0de614e4aab800700061d1c019803907ea41c201cc5b503ca1d1c2e785d3000600240788001117216b429c95570a16043c261853b0de6001c0198269085e03e43bc82b321d200e41fc8bcd00b206d4757807d261d01660e593a7078e102c3ee8c950c8100ce6bf80f1000216b429c84c30a761bcc3bc810f0a160e740a485291dee115401c840307ea206c2bf81cb108e0a3c06e88b705ee34f411186f9049200cc7958f5901aa04a201ccef70a5205246bf826901a20d7c01c81b5081201641118465254d01661af80d10a523bdc22a8149048e49840ee80c7064d00e622a81cb0a1a0fcc2bf8245123e1c542698eba800f1c3caa181c503961614a7393c127020f7c1fa83f300ee030c46a8287046235cc00380138d0e0162003ce3503ae126c7678129000e12fc01c94cc8013000c00080f103ca1c3c0268137298200248fd82690c9a196c329847d08fe563c042943c801307940788001000606c419194c10b5a3512001c00101e2173c2e987470b5a1de40f288b909860ff41fd83ed078a0a1c00481c7039603e429d853929ce550c379955703ca03442da80f10a16004c15f800307f20a740eb8243047e35fc24d808b0f6a0bcc4528f2711de3adc1b18fe480070afc6bf80d109363584a3184ad03ae000c1b7874d299a1df404e40139afe0794068849b0b6a142ca7b829f11aa35cc0eb800306de1d343be809d00e25332004c0f1026e1d1c00085ad0ef20f141f683fd03ca22e40098273001247ec0e486531d62550c16f822902ad00260d794c905ba4d540f68091278201e403b8009238600b421695628027079407881370e8e00042d68779078a0fb49e683fd002647ec0e4864d0cb611f423f9543056e0216103802e8027530400080f103ca16b41f687470ef20f1414383fb07fa0e642e785d3117216d4387810f0a1616140d781170d0e46e409580df10e646240ae808500262bac24640858d4e126c143808500fe08d4216802d0cde10e40b04085a2aa08c404240138d4e126c1438daf0092408c3ad87cf002601fc216802d0cde10e409088ef027a3f92009d1550462004a0aec00102f203c409b85ad279a130c43c93a881bf06bc07586a72982126c07881352aae464476780df084622940ae823509d60aec72785871fb505764528d3d0a41037e0d786a72982126c07881350b5a037c11a815d02c313ac6f2415d9d9e1a9c24d82bb0c7204843ad88ef1fca1f3c09ec8ad06d5037e76780eb0d4e126c2d693cd0a16020469e8449087635cc009912303d2037a095c2a50562197208bc3fd03ca174c0d786a7000216140bc83fb0b9e530424d80f1026a04dc2d683ed279a))))) (q (q (q (ReplayFast.packedGroup 6 0x18c674412f8cea584a094cd2318ce19d43038603074a085411e819b032e028c094412781c6170ca78859f0b6a3bc4001815b06f2130c29d85390db2049c0308167249a19dc6138c6510d209943f78aec80c347ec030847f00f229aa093c42f29e204240968883110221ec4428843228e1e248f683c7038e059c09786c11096049c5f28c41074a066c05287ef152104be5fb83cb188504b6a1c823523ad038e09680e30e8a01ec097807313f504be071812d00f6057c039812e82bf294c109887b228e01cc8a48a08825b038c2cf8745025a3bc44fd412d8b3e038c0968ef1025f04bc20a4149a6da049c4fa412fa74a084a096ca53119a27dcb0f83cb1de22822071c59f01c63bc43a2810a822f0fcc1f6812f09e9038e2cf807b0b8616d40ad8ef100060de407183df02022c0c096803b17f20f2c622403b822e088c01d83cb1882188c621403b80760e9411b4117873250e4440887b228e00ec8b78547024e310a01dd43910f6451c33b803a82030bd41de882315520752071c59f06f21cb40718b03022e04b40c9872d022e04b443e83ad271e220c3d48117025a21f436a8100824f45bc0ed8c40820317ec0fd829301ad038e2cf872d01c60ef40be40e389861c3c8fd81010d0e19341de80e2807700ec397411787ea0fb41af82230d12057c08b405b8daa130c2c5805b020216440a485cd2a86208c13982f50ca60fcc09382e08293016c08085912a860bd43299354817b02c4a148077017901ce1d883090f0e469412a83f300e64b64a58864f0b890406406805b84d20b4402d83fd020104b6423842307fa0522071c26902e210ac071812c82fb35146ad855282031a24080416b8f5e509203dc59f02d6170c03d823f0e8a18842e1859f043605fc0be8ab480f753c4261853b0a721bcc232863100c201ec9e4423f8b6a056a11bc3ad150508d61d2854682fb1b5438783b1046a0c2449c817d0b06161435e86f50bda18241c64235a2960fb48b3416b8b3e3bc411b816b046908a650a935326d905ae2d28ef100061b541bc816b0de2354427a94630c92520a0b5c379098608fc0b582290c6205e40ba846523623a549d4423f86f22354261839907da0fec1fe881b047e059c12181af04920b740858b79287221ec8a38246849309440934247848e510c6c34247a6da483c3998c20848714ec29c86b5241634f211fd1fb038e193423e847f026e234a11bc59f1de216d405082358e8a2ad2114c6d50986162c13485910b9a08a2118d2a722ee10220bed14b0b0616140be422f8ea2084e8eb86c70d8228aa0bfc67719da1cbc447888d10221d441098a53145a455c51c417d82fe05f420f94b1005e1bd4307841a817b550c05780b105ba009405e422991aa3b82113d4e3012d086e52a8a57147628646788a2e8427475ca1286c713b1070633f81c0841b16d466c41bf8a9a2d5203ec07d037d080e341827a840347bc555920283fb1a6428b41f989be07220f6c3db123107566b0895e837f01fc20941bb8cd21a4a0d9c581002d064e923866724ad05662da85a70141055e2db81931b29034e00f8067023d02d68ff8c48811711c429e406f87fe01bc00083bf01a501be000806f065e0efc04580010daa055a045c3fd07da02d4000806f06760ccc1df81bb062a1d242d894b90386200404540d38e1a1d22045c71b28d2034c045814110ce3e146d58f8b051607f205ac06f01ee00041d881d50b5e06042d880a7131206cc38681b9036e0cec1978333077e1b548c783fd0e761ce49b4849d08961af405a84cd257213a42fd406f83aa05640dd8001077e16bc2d883b1037e029c2ce80b10ba2320c172806f05b212c20dfc5af0e1a000436a805f8e72017a0aec2c91611056600083bf03f2056400081f1037206dc0d981bf0b620fec1fe868d0f3249d405b82c50e7604ac1718a490a8a0d440ae41838daa3c5a0acc1bb02b24b7c03a8659100200041df86d503060fb43a481c30b620e420c1c00107620efc0f6874882af060c0ab86bc83ff1164227415980020efc0ac81f9a89a07520acc1d50b62029c32c800107621b540f681f10e72112c24e8f3902b212c42a4907483db195432786d503d907de0c28dd883df4cc463d828483db1ce48f941e9917e465a0eac001037f0efc3a441bb877a00020c7c4d11db5060e2be9378825b1a2409641618c22501a0aecb15161a1524588405980b250820abc7390e91052629088a4828f3fdc1a98fda827b11849f7413197d2326a096c12d0c2e061c0c88ea2825b3f9c76e81831f2504ae008801882470e1c37b8193030e36a2024c0490dc9041e25d951f020e14ea02fc05f20050486a6094e72716048c03e806081bf037c1578f5706a641da08bcef91bee063c8034111897603e498b8538821f2b7c1758b528207280c591405b80b60a8206bc0d7163503c6124851081c7038ca27405d80ba1d8a076ce9f0301037e1578351069e3cf206ec0dd0326061c6c440dd9b16063478d40d1a46a43c205ac3d3016a040a067ce53116a3d52063c3fb080a1e12061c0c30296256a061cffd028e3b0a05dc4bb0a7203e429d925909fd02d68628e870b6e3dcc846839721c902a612795ac813b12ac5b34091a1a23e8c0c68df081173cd46cb81851e4502161fb807187da08b2014c6db0dce00a2030c4c30a7214ec379886e80bb) (ReplayFast.packedGroup 6 0x1b9c3b3422187962f9a10ec76d0f3a088405c421b96c234d203dc39d00f505ce12681728427013493c420583d6169c66141eb8b4e16c46488cc683b7130c3b091fa82d705ac0ad41d9842a0ba414c41d78d821b6cae041d5800617820e0c06f1f8506669ca91ca832f20ac3a9881729ae16ec2dc89a7245105fe35d84e72349037e0bf8197031a3e5478f8e41072e3e3201cc04f0072037c47140398092101401c41799252250c4d6817d060e0702023c179008d065e6ee8d931aca0e5c6ea417f9bd206347cf417d874a0e8446c4173884a4b820b5c001052202820b2c2791c3d01ee03d839a82bf057c4e8934d1419057e6a389e7079a27120a4d4b9234900ee01d89fc826b1bf454c40038e8e000a098cb4105ce2c8a096c093096904a64f5945f13fd046e5fb8cc9043e2cda08bc4bb2b35000e2e980028223198428740fb826a046c1b9816480c3018451540bf82024b7202ecd4713ed00b633086c1074a1062001c745005a2ad407d802d00062ad201dc9e9002a2852001c02d0006289c51481011e8a45f49d0805c8007000c01681670b260f6c01d8a29020202fc44a89dd02d6480a080c6db0dce27da05fca430252294a02ec66103324cec05f403b876200ea02dcbef196232bc36081da807705cc2148052805b1d1400185c300ba167c01d85b502b60004aab8539026e00b408894f123620de408b8131199e028c311805b013a4ccc5fc405b8002040402d8b03035e088c1fd83fd06860fe416e402d82f614fc016864d25b504467788c2a807701742cf80030b8616d4088815b0216555c29c94f128f61b648d8800106f204c46aa8001022e0de4096887b228e47b458f8101160600ea088c05d01f73bc42cf405d8006164c08880fb0b2616d40ad8cd3188a48e402e412182da087207dc41d0292057c09092f5182a03ec62d4121800205f4360817f074a04820bfc6c117a230b434f8635163505f662183a5287221ec9d58bf682bf057c97a8adf182a05e4a8c8c5a82bf19840af817d002a2f7436091d51106202423d86ec82fb30b436091d51106202423d8a9a82bf19840bc819923ee057a0bcc3a5075a2a8a0afc6771af211ec55f4149997e33440a483a5188d05264138c4682434ddc43d91fd03d5044600184f90b8616d4090800102b60c24a7192e3076e0d140b9817703620814088802e8243000400184f90b8604841d893811a8904c69059154825f16d42d3815a805b009c016847d10ed04861d8822704d1038e1d89302817f26fc1d489e080f7274c4d9839f135d014ea588b98808f31941d08aec80071d1402380030b2601ec5298a570cee014c2d384bb13f2105438883db017e278c09386c506c21b4c93b86bd29821bcc29c8a4f085e04ba05fd2e311ca4c9c4e08a4f0946273a03dc0470006164c2da800102b61b5421084bb24ee046c02e807b0262305c2da815b0b4e000409083df01c6028c3798537087a0be4a0b8fe904fe02fc13140e38bc619d462288df2472038a090c09d188a2fe400a806d01c71fbc57840a3a586349203dc4bb02fe000202ec0011a2a325c6938c2708ee198c373805d18ca05b41e592e680bb0f6c472932725b234845b1825f02f9011e3a280a30006164c0238a4127e22912023c0a30006133c2da807b0a16169c0af86c123ae220443d91470242049c071889b032e011c0a486f300ba1542071c6c123ae220440887bf07b64d7436089d713d626dc1b0830319de0ea40714121956a05e40904197845228620a4c14914a101ee051815f0d82075403d819683ab2864a618a10832f49bc51d40a38e8a028c00180010842164c2da815b1976065c0cdd2f5197d065e25d817f8daa0f6c96c88e501da193c32d841b0876474a0bec3cf0f2d028e3a28003000216d40ad817d01460484616843118f1048636091d71102204444188210cc20f6c47283b10ad631ca051c6c123ae22143c4887b22ea47f444088111106202400086d524ee04242d3850b099e16d40bc89cb008e04841d2816d2a3a21fc0cd81970d3a12e425b826f04e2028c47a81dd0f161d2c4bc80151235048636091d710f6451c441882100021b5493b811b097610843308c410de614dc21f843d188e19dc9b68bd1078e0f3c58d868305f23164a2b802e808f1b048eb88811022220c4108661295223cc28c94d32aba011c11c8497024105f60be8c7481db0f6c7a283b102ee03b20bec0010cc205e40be887b23fa310c0b6951d0d2e33442ea8bf682fb50e41d683a50fde2a8a0bcc4770cc20f6c9938f4525b2059c12f897102f21a5c133417988ee198438191d724324c7c441415f942a080452a412f8d7e04ba09dc677228650e2097c6dd025d04a6a21888d241215e423b8c76824f1abc35a805d24ed04860a784ec81c71884409832080f7080450740539486285c8e38a388007000c2cf80531de21d144fd40538006038ca78859f0b4a1de403d84c3024214ec29c8379082a1b6421782131106220443d8843228e47b402986c11096052203dc779021233b420a8213110221ec3fa914723da014caca81d900c327b400a8a0080a728241e589f68007038ca78810900f6075c2cf85b50b86049c77880030142142c26185ab0a7614e41bc8c2b186e1b64217812d00c2220c4428167279253b40bc88430f1201d409d80ad00a604a40978c251882)) (q (ReplayFast.packedGroup 6 0x175c2e78112828f0c1c1bd413b8d820cb2002c00504cd048e00281648237001439a4113800a0752076c00503b5000e002800280a7001402940df800a2aea06ec00501d9034e0029204815700141f54085800a40f2040c00520a101ce00291dc80d700143b04069800a132a033c0050a250196002837880b700144694059800a42da028c005093d013e0029232809b0014737404b800a399a020c00505f100fe0028e5880730014708402f800a00ba010c0050101007e00f840d028d007e2198f2c803b535c2bc847718d9005e3a187690e8a0f8c0008017003a007c59c8bf9199e02cc25193751889007e00b801d003e008461f8bf31666564c66140218cc200fca54854900421bc401c403f966e2fdc1478c42807319846c786c10a4647544418881108620440a184bb2621007e00083b125e62bf44c780a7003e00865978cb1288e2fba00fc86502362afc1d6907e803b0f8c0008ccb166a2fd46648661051e1b0462091d50e6e340457e887b1972059c65791fd29ad005e1f18001267e4c9c97e86b50d66028400c8017195e33242a4827b093a31cc05e8abd092a18da00bd327002e2fe46678cb3188a007431a8ac0803b188c00e88530699007613283a10cca1c248fe917506ce536441d84732c1632f200bd3270daa198400b8bf71962310c1d2942b110621ec8fe917529b232ec83a8c7504f62afc132923b15f5005e33086c111e652a48ea82150a9222041f0805b18762fbc55b8307050900463328234800b00444b180170e8e0b2400288a30022029c00e896f0a92252c897401d8022525a00bc0111146056c1a089730022525414f896e800b005c00288a300020fdc0d18d00802f00141ed8005002e01cc008963302f616ca002c8a300ca007401f80ab002e000418a801100e6029c164806700a2013c00f804d00d201ac09d82ff00720fdc0dc83f307da021473a81610042016408f93b909f2091409181ff0082001408980dd022a0d4c1548157051a36c2002c0391146019401f83ed07e60fdc1e3806902760bfc00b807301a600140bc88f68073228c039806f007e01a4032813b05fe228c00e80ab00ce013c025804d00d605ac0d981c3080a037c01c416b807e01a4032813b05fe05ac15e811282d7012c026816b007210220b5c8a3002201cc05382c900ce01ac202856f1c5504ee4518065003a00fc055801100e6029c1648067009e012c034806b07be0b7420383fd2c6606cc4a5932a800b0b24027804d00960c7c4518011014e019c035856f0b1216dc0028478807f228c00083bd007e0fd4451800100ca007410895e281a7005c069813b1289034e45180170cc204ec47c828f126100fe06988a300020ef400b86d500e6019c032806900d658cc0d9803e81a7228c00083bd009a0fdc0398065080a101c0d18017062a004405382c9003a05ac3a4931d015a034c4a5818882d701cc00b80110b65005e451800100ce0194027804b009a01a4035873f002e0ffc0d18407080a1d0c68082dd00722cb499a8113914605f446283ad1285005e45180010b5e019c032804b009a01a403595b3002e0ec445180010e7e019403380690b5e01ac026804b2b66005c3a182a525c60bfc00e80ab00e60b2408983d52656228c00880a70592019c032806900d615bc59686891291044e8c78073914601cc000812f02b206e42e182a280e716d400888a30b8605aa008c01103ca012c00885a7009a07149e688a30532034c028800100ce0194034806b07b6005c26185410d6a0fcc1f691a48043228c025804d03860fb413440118042007c00e804b009a00444b68073030256ca039c0110042012c02685b1218500463a480110042228c03983c707b60684089897b044e24da0d0c5ad1e020ac2089c2ad133901ce4518001003e0074b1993cd0b5a06041f280e7061247844b8890100521cbc4488843123a25bc475947712d10046451806f0022084a010c8a300ca000403983bf0042068c7a281ad0096013c00e804d080e101416e82bb015a037e15080de80e7129c010c02100e625b43a440738042228c0338065000201a4035829d0342005c1d891b524261d22010c2131146019c000801f003a0084026806900d60efc2b88f01022618c414e806711460194000801f00d201ac0d0801705464ee45538072859f51f49f042c980ca01ac25042bb809a012c20380388563019c028804d00d616b42b885388553237415488c0855f19dc49242ad9246266c00a893c85574d049b642a9918a005446b42a587ce574452d91ce8543247447583c9126d0a7e4b18549295225a20ccd4430db60662020c041112e48c214ec3f729410a662ae8212852719f452641efa60607ba133c2670fdd0a3e1d28ae128550a1613283a317220dea0b2c6d504f205948db903c84f70ef499a87ef25360dc48aa40b3860e0f2413586790fa2188ca3b821f02ce1bac42281250eaa02cc0e64275a232423c16090c684e7380c6f182c11bb109c64148891121e15d2137c697090509b600089e084cf10a40b2425d8d9e17d400d84f901c5095e2d68f0084ab321c0528ada84a7198436083a514c50946993801a849b1aa45054247865e1af2121c001138d08f618a8000846f07d44e1423584c20bac30f42298cf2188c1be9476844f05b457492830d3a1a94415876b0c8a18f44c642238796) (q (ReplayFast.packedGroup 6 0x12ec044833f028a2cac20381a5034e0c5474290b121b6416488e9117008603240b24145897601fc2af890d26c10226125842507f2034c03e890c80130024202803587fe069c0d481e121b643cc01a81c1010f05140a44035862a0c64a608f06801307fc20283ff034e06940d4840703c63a1485890db21e6010c0648087052a109482c82b30aae00d418b890700120704119911d2686236ca568525222d021e0f181e1080e06a40ce81a5034e0ffc0ff81ed1d0a3ed4044840521b642c404380b11c09021e879828d0eca021c11b82bf1e0e1fc44c794c083db3d148be81ed0bce240c5f541ff834e06940d4840705ba05cc4e341f79f66380c0c690f083df0dcc1b8802083bb11a473482c11ce1076e127824b067d075612c92a2839b15746cd41c18002060a0dec27f18360b6c17141b984ee06e41fb839283735834a2e41b3a20a3c5418c90e6832f07943a4419582b61d22020c0410811064e01d8a18832328241d18a52830b220440888850dbe15244318196830700e44ea417b8072285a0b9d08721620b0c742416b832631a209fc109027d05660b584c0829f0f04aff40fb8ac203ea0a5c1890771051635c818280fb01e403e413f93ce27e41d189b0821304241d28a9482132a0c1d68bd881ff12ec2af843d058d03ce0f6817b0039028e0518d2081df1b549c9855f1efa46c2067c0cf01fd03360528da2812319e433a8b5e8063550c018407187c21fca022c13f008900c601880711f0a03bc000822d06663e8c0a5833b1f1609046d580cd062a02441b587cb0f1e07742da81c0812301c41168001006203bc1998fa301220fb47d9409186a23c8c0de8fc280e306ac03840818aba02ea038cfc3006300c403883f7006302041ff8031037a2812018c08107f602041ff819500620ff438d9469047a219a040c22d034a000418a80f30102024416a817281e710141164081810210140008081034a051418a84070123024408480f3031a468487840ff81fe42120a2c3ff010103fe0678f6306a64362040c00101de08b40d9833328d202041a78030810306cc0778001045a0cec0c2833328d209041978d2b062a02040ca94f102b206440a2814f06d61f1c3e4879d0f2a03fc5c783fd0e360a2c1394159a97203ba040c125038e01bc0ac8081025d06ce0fb8fe0830b3f3c0c28dcc832b365c0c28f348213365c0c68f5c81df07c408483ff01de1dcc0c68d8282133ab46d58109013e065407783ff03e103ce6cb8de31b56380c4338df0808b03cc02280d5252906b6186833e82c7058c2b741918a4e4d8a027c25b009d05ae0b5818703223aa20d0c4bb0a7615042af844283170844159418983124bf4599899500021bc43a185b11986347c1f1818b17aa519c630418b862200042d8818b183a02cc68d418b84d61c343789363060219843608253074a10d41e48b590daa1cf440181671b71062601c8a1282ff0f740554119a59a0f3408c4057a07e1f6cb034039944a015c01c8ab482230f3417582aa8073015c51486db0072289c0bf8663022226dc0948251138d04a617582ae822300e423a8a2680af00e43a18a26807328940bf803914424c4c4428753031228a402b95390b62287202bca2502fe1464511818914521a04377931311062084331933f0fe2271c1e383ed07e60f7433c801113fe04a44f589b710c2015c4eb403980721d145144039807208042d28a1e807328943a28a2913d62ad40c58111138e0f6401c8a1b274a4aca088d351144900e65148677144a05fc33181110d1e188c1748a23282e00e41008a1e807326e401c9480831718cc512417f82fe28a43a290ba82af055c8dd417f82fe062651286c1251a4e94512417f944e05363a390ba824749740a6813f2451046635086950d361a8ca8b405390be014a02bc7ef0422015c21493430cb2048a06dc1cd038e036c060408182b60a4200ec01d076a2b1a00ec3b50d9e039c38582bd003612640c4818b02fe1b640d0808102ce007441588932405020638583b50d9e0af400d817f035a4c9c18484750cda4cbc1ca83f30cb60a0c12e81ef0be6183c08c808083431d0c37a417f86121af405583f302fd062e00d88e509760ed41ed885f25b2037432d8429064a106a0c4c3b5057a006c0d681fb264e11d43a380e7031606845a78189144209541308665052e1e8c8a39211182106b6ad284f909ad06860c5801b264e11d433686cf01ce19dc33281a116a6043c6458a4104c2163c24a80a510aa20143d2848926ca0a5a0d0c18b00364c9c07386db03422c9c0c58475076a006c04b82bd0cda1b3c17581ad0c4209742fb840508060cd41af8a1e835b062c175866501ce10041e78bf083431254332944316aa0abc448854905d620845a1944b11ca188c5a8418b80364c9c23a80e7034229841e7818a83431d1c23a8adb003611d456f8aad16aa198c24a85490f822b3c31188e515b9062e23a8a8c83132d3c1758ada82fb0194620417989661ba20b5cf7f03163af20b2c03511b5058654480151591038e9938000817f1d145148165047605ac3a380bf0db6058436181650e2215742a181790dfe1bec1ae8623147e1bcc4cc80e313ba218c4f84179948608bc436416b82d61d1c513416b82c2142405fc74702ca0584529823b017e29020b2c55d025228920b0c55d1435056e2e181578ba6) (ReplayFast.packedGroup 6 0x2244410858f05d202b4887859702c2415c56a8b030012108c08a94ed081102b63a3849c811f02941d08df30ba243b2045cc3317ce1e4c09a406d811608f413680591a5a01b41e38743011608f4136874719860efc02c8d2d1b0e053c05e870b092a023c12b85ad001212749958037022a1c8ca7894ed0b0a072c1698408811f023c62983cb1815023e661961120ae22348ad8dd70b2e2b2462693d11805022e00e80590cee1d1c661808b00da198c24a84770ffa09c4901921b1012208434e869b2ad2163c52387ab013e0ba412f91691525022e02c8d4f004501b61108c3280b31d0c0738c67047a09b41df87471986326424a805902ce05b468b873100da2bbc1d080a509b22d9403dc3df017a1b2a036cc99092a198c49f93350c6a196c3108b6523f619e4106920680b301643a18c9901ce319c11e826d077e1d1c6618c2900da2d941ef814f15de02f41d080cc80db1254331867900da01ec41e40598e8e330c3a18c99092a039c633823d04da0efc02c83c71b0e053c9c08aef0742029436540598e86039c6338c29060e1d1c6618c99092a198c11e826d00b22d9433c806d230a01ee57787d71042546c34540598e8632640738c67047a09b41df83df029e4e0457783a12b9d008e00e8c5a80130fdc1ff80430002002401185ad0346016450780011452289c50f8ab513d63a6c5404059800201ea011c0090086000420283f707fe07940f08ab500b2008a03dcab500b3016400e40238382217c02c811d0b3a06ca004c043038200041fb83ff0012079420381e30b624bf43f88743044a271c32486550046036c06080ad02ce0ae403d8737296216744ef407b82f61984364807b0e2e21ec8ba95ef00c300e44fe40238b62079424e86f10e860fdc3f880430382000420283ff001207840138023034204742d090bb11d1010e20283f707fe00240f281e103c61b54021870d0b620894378864900c212ec08388352955018636a8337234a1aec2a0874f0a75010e18a840507ee142c00481e503c2073c0cb80430622022403085ad093a023c0858677011641d45f3866301a60eaa045c63b0daa198c24a8bed17a21f7c0458426811f073c0cb804303ca018420283f707fe00240f0808e81a7438c7b780352221023e1888089093a2ad4085863b092a3f5c0478c4322de0f2c449910f21da1d4c39183a10b7e2afc2a1927d00ca263a047c4950cc61b5400a8c390fbe3104045c66d00ca18bc9694061839e010c0f281970112022c18890a1011e042c8b08c9f00c22fb41118c38811f042c51287ff1886088c5fb408b832e010c38586d5080a0ffc00481e103c61bcc19b833d234a1aec047842501e61bcc21e808b0c39023e3798009041e034c21e807d0a790226696801c8087065c1ff8257003a065c02183ff0e160fdc004840703c619c493e8089015a023ca2782b504161a1c07f80d281130ffc203818a808702241ff840503ca07840f181cf0086037c19e91a501de03ce107802081bf073c0f2819707fe022402184bb00120af427784f90a72536c19240438086037c31d40ed985e322a06fc5ad01ae12542de8831228e486c90194430d3a2a4c5238c1481af330c0f58c3e808716b43de80430b7a20cc6238ac310a232fa044c3ff032e10140f087b701e62ad2021c20518c500d61a8814103d1002604481a5034e101c0218009033a06a40f283ff080a077416e89c700023d1458d80ed25de035c06f803481db077458d89c7000203b4064874881db077401a83cb16ae05b406fcf91069e3e9201acb0f02da00d472240c981be3c04a7840359f223e6c7d78239006902260d281a7080e010c16e8009035207840ee89c700020ffc202808680870ffc0d3819d0352101c0f18043084a03243f8930b0466263c4838281038253043a182b30111032602184250012069c0ce81a903ca101c0f081e301da08cc115824f0272057c00081db067a1ae435d80c9010e06b49a186cd0aae141ca1781de81931094064887c82730e4c42f86550506141c09c40ed884a241c14082b30fd9010e00481a7034a06740d4840703c2078ca64804300422cac70780ed00021b5490640ed84960a5407686e103b503b60e094c1298e0ce48f4807a811301ec19c4043834e069414a8407033a531c00481a903ca078403f8cd5080a010c0008089296e03269c18aca8113350c4e1404380fe335404387490e163acca64868304061bcc21e81bd00fa012c29b4009880a0022009cb1b19be2d72004c00900020ffc0f08013010d00d6064821d07421ec447e4013834a069c203803505ba0ffc0ce800900023d140d4801301da010c3a1808902e6035e58d816d1661022616e8f951bbe3e9c58d83a51671010e7da80011e8a03b416e8173163605b45878b57002a2d4a009c3ff001200043788035034e06747a281a5080e004c021909d1f2a06346ee404385ba035c0218ddf0586227c0c68e7680873e3483b818d1ba9004e1ff800900021bcc9a186f10d62195c01a81a5034e101c16e8013270500d6004800107fe00d402189872685010e01a800900020ffc0d4804329e2469419e86bb0111010e01a83ff034e002400081a5033a06a40f284bb01120cfc18580430a4a0514a7f833c828b00040fb8145131e52b43f88649158a1d220a2c2950179010e0f081e3035200d41ff80090002)))) (q (q (ReplayFast.packedGroup 6 0x144d240ff800a303207cc005169503ce0028c4481df001465940ed800a294a073c00515d9037e0028cce81b7001468140d7800a3192069c00513f103360028a26819300142cd40bf800a345205ec00517f102ee0028d20816b001461340b1800a2d8a057c0051a4d02b60028cc4814f001466540a5800a2ce204dc00516cd023e0028cfe811700145784089800a32f2040c005176501f600285a080f7001463b406d800a2b5a035c005154901a60028ce680cb0014653405b800a167a02cc89d20ca102202bc46f04610126002859d0b3e15740014043800a34846118c40807300e450740058e8e001201dc78507da49d201bc20702661abca044033806619340ad91be806700dc01985a30986056c2ee94db01f214e405d93c6806f056c01985a3099200ec05f91bf010200dc04d817500b6000201dc5a30986536c29c83f1022500de2d181568067056c8df87b32bbe194c0d88225156a056c3d991bf033a19342d18069026e130c000806b0de617bc089855b006653c425740338daa4b2c8ed8209107d008e0248032803b1984167401b800a1d22009c6d5048d00362ce8005800a000400d4005811200741df800d003600ec0218015002600140118a85006e222c0764023801a007400a83bf003619c44c98be102da089c02b83c724fa2c1a002c3bf000a003400e801b00ca12541df8059004501963fe94428047005433184950cee2a341d080a5022201ec5874013801a007402183bf0076006c3968be30cee198c0098f0101ae029a009c01d0e5a00345f180150036304423b816d0242046454780230025010e0328043187d01961df888b0075010e00e801b00860034a2187fd1859010e00e872d0336003201dc00d003a0c4400d86db2be600ec8ff804309ba26a2021c00d003a005401d91ff0622003400e86d5062a19dc0df81992886458448989170c5618a444781d303a219b4a8a870080770c44635803b002a510c5aa88910a8615244108bfd2896188c0328c0080770c44a218b551122150c05a88212896188c0be4037874205a4a21401b8072006c01b89b480371994006801d0036271c36d814d025100de01c801d0e5a11d40c9401b8072007401d801b264e0bb400ed4750e8e1d0c00e8cc680570024050401d80560a1c00e80a5092a01b401b85731c2e41749c180b1270201dc03a8c8323b20cec15e4037a1561c9c38f8723003a1254015806d050e16d43a180e70e16023c03e8599006e4e0c0589381015e563c03c807702e2009427c80432082022c31085c4808719cc14382eb015a04840218b56815b040c021c68323a500de036801d092a00ac05282870e86039c0068df71b9637841d083a70206317c5c382f118ae0f7c0218409066a00da03ec08f0e4e1c7c036801d092a00ac052866b050e16d43a180e7001a165c0568df71b9637841d08103189e00048ff87df1c2a31042b385cd0de60cc403e93f9006d023e3938723003a125401580a5050e16d43a180e7001a0ba42038403285200dc08a8ded1bee54dc1d08e1523fe1be46279471011501b600e84950056029414385b50e86039c006806d011e02f43938597015a42ac6fb8de10742101c6278037022a47fc6cd8e14817b02f424e8e16817b1744a1490be811f01b400e849500560bac144808f000102b69c193810ba2382c0b8408f803a00ac05285b50e86039c00683bf267251c4098828700f501b60fd801d092a00ac052866b050e16d438594190cda569420e84891016217434586732b1e0004562806d0b31022e24a80a50cd61a4442a88050f4a55a42458c5f0c8a3532036c3bf003a039c385866d057a4ff420e84f909121c7419e880b080a217478c868b0ce6583a015c00100da00ac1df8005800a0f0a015c01d00020efc036867114e61254331874301ce0034045808f180a24fca8386350caa09e40158b410a0e08a4674408f8fbe24fca8386350caa09e4015850725f1022e00e800100da19c436a84950cc61d0c073800d041a022c047806318ae153c99a863510ae18845668b1a811f1b5460793350c6a153c3108b1910ae2b32045d3350c6a18845a08679240d01b63a18ac280b3165c25e8f010e6257840d1849d265500166bb8b8b061a100c002943080470f7c0a7401d8e8631e2006c00d00722852006c747198608f4136805900da022c00e808f004602b4006408f9916089c6194023811601b402c8747198600343fe87471986016433b806d0116003444888210b1e125411e826d077e008c56f810f07be023a006d1ed001a352a045c06d00b208f413683bf0e8e330c696808b263a03240a780cd01a6330c5fb826d1a5a02f4066cc3317ce31ac59486e7060e03d49d98167030e4bb463685ad0012071ca788158819308f4136808b263a34b40368059077e1d1c66183df07ee0fcc1fa80cd18662f9c6358b290dce0c1c07a93b302ce061c9768c6d0b5a47ec06494f524a503361ef823d04da022c69680590e8e330c06680d397ae2c6c0569210819b1d1c661823d04da022c02c8bf7017b45bc056c8911042546ca25408b847a09b4696806d00b219dc3a38cc3015a0f7c0458495017a44fc3768677074213643f48b14817b19dc5eb8aa316361b9c175937d23e2163a056c23d04da34b462187471986016433b823d04da34b4045849500da0efc0478a9322de) (ReplayFast.packedGroup 6 0x26da01fc5a5014500ae0158038807b34b406e4037876602ea017c06d02fd009e1d28038804b0f8c004800f8b620092005c7450312002c3f887450de21d04342802500b2012410c80270806135486981af105e003c18280f1005e00dc8768e7926be057483c40378016441406a95370ada2a9c77f91091a8a1144839402fa01e40147ec877b0c01009e00587f100b2299a012c6f10e82195432487f10e8a1c340128027005e045c09e8347006e06248da838f024e387201bc0490e1a1bc43a086490caa00bc25d853b01fa400c73f8d5b28764fec3d3402f897600fc2b08409056a0ca47e440278e8a00f401280490fe201643788909004e02343a086850ca619543248219039615c407e919f24e600dc017403d8e8a01240128311004e566c09e807d1c39009e35d84c709864bac80140258de21d043f8874521d200f40258027004a01c418880cb098603640648e8a81b31bc43a0868521d2032c02482fd2b7a146c0e540cb8fe21bc43a090e9007a012c013802500e2032c6ac85410e8a53c403e878501d9032e3a283110de201f4071407185f61bc438684bb007e566c1a3844308ca409c36a9363066220b201fc5610abe00fa025c0490de21d0434290e905fa56f401e8653043200fc10381f9009603e2024c07103924bf43f992ef00720124116407183923cfc06587f312121ad406c81c70fe2023c8d2834502aa100c6e490eb00e24b7a069c819021204e4069814c81f349cc21d840e81db1d1485d8a3081c7101c70e853701d2464a06dc24d0a02107c08e406987ea217cb0b811f0b1a466c9a34043808601a2069c115074621f2065c269007103065de80c0817f125403d40bb880e06e2055c3a31b7902862da80330b8d021e0a98086811f000401c40238b6a006a003cb3701be028402e808f00020ba405580bb000e0e94621400780020ef41f182e90812008c03882b3066a211c160800681770ef41f184090e1a1b5498584250dde26543f882b31242152c2d787f32006070a055c0a100ba023c62183a5080a028400b81cf05d20004050805d011e0ef43a28cc307c619842d781a30356165401186891976310c9b386428143000402e919b0cf2006c2da80a11b0e00cc05580bb18ce30a468b826b074a0e0c0b6826f122102ee33c85b5014200cc05586611d8a310a055c0af01ae02d405f826b02da21a202ecabf003f02ec00f82eb138d007e06580bb0156007c1f98403028a42bc02e8a54819702ec05580d3073202ec0558665076229544e389f701da040413686771b49007e05d80ab050e006c2da81e501b60f6ca58823b08124d1c1b289c701da29040718891111e22343d68821102a1d448af826d14aa098445588a913ee199433b8101079e1004166884d2ace1a3c0658217149a116c0338cb1010e048c00f40e3939a295206dc0bb0156034e52a89f701da4e6450440bb81760bac59b40bb81a602ec59b40d3800202ac1d88d8707da006c0ad87fa81770a1c05580db0176006c0ad80d307ea429a069c0d31b0e43c2069c001061212649e990a70f062d849a381d51d0102ee0008287075a011c05a80af07b61de47a283cf24224b6405f8167112219543d680d32ace02ec3798d531961036e055812f003502ae0558377166e0bac332828701b61bbc07c83a101c6048207cc37713ee04fc14940db944a02ac59b86650742036c071c28f17ed036e0558377166e09841758665050e02d409083c90536051a055cb3707c609841758665144a037c621892700da220c3d4933703f600041d88d01015624e2069c6650f5a08d4ab380ba819f347c036c7450de20ee403680cf0dde036c06989f5295227da06dc06d019e038c54380db01f20ec400040f981f20eb405e406d819e01b42a48bf681f31ce488140e38d6a020206dc6f10031033e39b800d07ba1ad436c86ef00da036c39b873901f2000496c865b0762014c993898f1a021bc435980cf080a038c1b98e1d025a3c12067c6f1260652e406740f9801a446407c92cf071e271c0f9908f04ea0d3c74440f987320ec41fd818321ce0c0c364834f0e32220c4388843147e181452040e3a4e6058a06dc739002e0332047c3e925c60002040c3dd26b901b603686ef0de21ad41ee935d01022a1c56a8ad30d821984311944714be56ac993839914ee23b438b408180da1bbc378808127220eb444187a901b6038c0478b4681c7038c04040db81b601b404093911106208437880f90c4624d459740f981b601b435a83dd0d0a09f4ad583fd05be085447940db80da02049c888830f520eb4378808f01c62d22047d2f118d902063788a370dde1bc451a86f113de01b404084a3138d020636086f10d6a56ac9938399253227bc0c1888106c2571a036c6f10d6a036c1ee935d00da053c04086c502321bbc378808f01fe036c36c86230cea1994a6e93b52562076407c414f8de21ad41ee935d00da1bbc04780ff01b64c9c25180f8829b0f3c58d404f809e11ac16e41498b2616d42e381e50091028e2d78dd6800b00140514145800a065209fc005032102460028090821300140844139800a559209bc005027d011e0028046825f00140974135800a08fa099c005182d04c600284148253001436b409d800a0272090c00510e9046600283ba822b00140b54111800a0eba087c00524a9042e00289a0820f)) (q (ReplayFast.packedGroup 6 0x2400181cd000200240f285a7022614e49cb95cb03960fb41f9929b0021000e00481e50012056c0018ab3001e07c2001c0030012056c0978135001606bc0da850b00020c54012800d0fb2005c524878524ea031c1fe868d006a02da00bc0931002016c042855b03de158c089400b801200940978001001a005c0018019011a04143ec898903f2016c0054019802e0024097800102b6016455940178012056c3c28045001200940ad81f113121f640b387990f0a04d4097800107fa00ec02d83ed07f602dc06282c503f21a340418099048a02e43b787710f961ee4179801705ba2224131824900fe092c2218447068617648d84017848a000418a800902b61d146c3802b16361b04055830701860daa006c00902b600342ef85cb01ca12ba006c00903ce0034004815b03e21e140008135062a142c1fe803b07f602dc075868d035e00d4524400d8012056c070800d1566003e0048001025e0162006c07900ee01d463e80e100120234000812f004a000c3ec898903f20fb4005c3f30109000e004815b008a0f6c00180d08013003c1ff800907ee003a004c01b0012009c0054009801e00240078017080e101400d808f062a00bc3968019010e00342a490cf1eb643bc852835110ce05048cb8fab0f8e067c3f08e7b058a0f5a006c01b001a009c0778c3b005a32aa00bc0290036003400f85af002d00a61d2801b001a00bc24788850ea6003c0e784dd0b79007e079801f0111003e00b800f28a2006a00bc0170035003e01480372a86003a01bc03700de00fc01480010daa012400d870d00bd003e007804d0035003e0148049005e387400d93dd07c6003c0e593052a8900a60178043005201bc7454043808600a600d814b009a003424e932b1c5600a41d284dc80930124116806f07da00c40e4404980aa014c00d83e3009216c4a5c95430385016602d80112a05015655981f100a701bc04a404b92e21a2a023d1472756484458d40438256006a017c14b003500a605f80ac804f00e42d7801680070114017804b03ca010c01480250b6a0f1c029885f007200042e386d51a024b6497180270c9e000c02c80010daa16d42e3855d02924914a954003807200044c781e5035e17bc089800304361382021c5b5078e010c01c800100ce171a021c3fb008601161d8808e808707941e3840900860114184808e808b0184017934702b60f1ca5880290b6a0e3c02286f30b8e00e2022c655295a186c02885e100aa1352021c3c7005e1024a588364805304bc01c402787b6046a012c0a10071007e00f800b004a12ec37885b1132a4bf401480a7014a192431180272a3e14ec1a384630da6474a013c125017a0c1c736402580161d1405680ef05e201ea00fc01f0016019403180bc803f002c00f800b004a1d14188818f004e018c5f784db091e22143a9887b23fa220440a813b0dbe535c90a923f0c5618a402285b8804f123c442875310f647f44408811102a52a43608959193a328c09d86df0966535c43885150c5618a42dc85bb03fa0112012c00b132a4bf43a28025091e220c421814300c6148c5fa4025a5fa26542d8800d07c6010c09480b30179007e3828c9e8017002c65d400f80b6003a005d43f01be00342da849d004e4bf42d883e30012007c005805b00b9007e97e801f001a0e640128047137d00a61f18224804f32c40148027188500a657a8c74802b361c0148015015e04cc002810b016a024405880d7020e043c3999333043e03d413583071122223c31086270c4a05bc3f487ad0f864cd4165835b06ae09b41778141063605e4ad8402980d600a45b28c671a462ad400383a50cf900a60478d87003e00a4038810d149a08dc03689c680e3007c58d8aa3188201b6a8d933280d7361c6148bd7005204344fb406982b600c2030d19b011d016e1de808e80830f7c020404d803216c400b80388057016c02640238cea188c00e4015803e039a008c3db07be0f8c1e3802300222ad409c801b0142005402e8103009a1b0438c887b23fa45d41a583ee802b0fd41f68145214d004636a83db07be0fd41e3802b003605141f6806900c2027409885c701420f54099809f00222a1c035801501cd0046332801f04c24db436d8891111a10043d4915b0c42188c14b9269188207ec379879b0021018633b806d0376007c03083ad03ad01b654381f50dce043454d406980ba016c36081d72c3e04da02dc05d013a0bac543801500d5008e1f18022809b022c175809a804303a4010404b84860f6c4e392e306121b5469683b125b23404a58885f0c9e195404c93d30096138c0048037025e013402cd27f00b64f1c3c28d9b137501361ed89c700960ec4a588d0125b2026401b8053098a1b54184804d10be03ec2ae814927d601cc06d404b938e171c2da803780360036006802fa64e023a006c3dd001a34041d8802e801b0034121402f8e6e1d14006824325e6033c01780c9001a068c24e8c13138e025c995400d801a0ff42018039000200bc0349302801b00dc3a2806d00020034025403780b21d14036874502961cdc33c800103821b24a1291f5144a287c0c28623143a2654511400d8e8a0fa439b82bf01020ecc8be8037061e05dc20480c10152003427040598e8a0164036c30907d21cdc15f83b1019e00bc7a2849927a603240db84e080b30004066404b85d6) (q (ReplayFast.packedGroup 4 0x8b40018001026a1b5400381c529e2157495d8d3b0225001e00280690011001600485b50b8e003c0048003039a169c005819d02261244a7884bb02b6530436a92bb036206bc0a880330e8a0014388864b0cb21ac435c88e70a6e0034008845f01d250c420482e307aa0cd40698971000e00ac2fb86210039003632c864b0e22002436a800302b61d141cc833b07fa016c2fb82e31a7e0444310800700560034025401183aa4f8a002c0090006169c00594c129e206740d881cd0226056c36a92bb08ce004c2ad800f09220c540d7803301ee059c3a28429007a0604b0780990cbe17ac3378011054e005c20182e321420054069862300090046004800329820c540ad874507320ff41718971002a00140118010800b31040029377110621ec41091750d1e0064543804713910066175909f1625005e0048003039a169c005819d0226056ca6086d529e24aec23381b102a21024020821a802712ec379832b1a6a004c204400f8012000c0e685a700160674089815b29821b54a7892bb08ce06c40d781510066192432886550ce6156c96c87d9001e00642fb8017114e46c4a4940198676083c0108408802f0024248815b0e8a17dc310805111aa013c02b82b7002a0e6400e801180560454857400f8daa0cd41b8832b23a100362bd88548017) (ReplayFast.packedGroup 1 0x1c800902b60014018800107da000c0028009025e0722001c1e50011000600481e5001204bc004815b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34783 : (runProg 6 (evenMask 217) (s34783,get4 s34783 0) p34783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6547 := (m.poolC false [29, 39] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h39 h46 h47 h56 h64 h78 h79 h91 h96 h102 h103 h114 h124 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s34783 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,Z7444,(R u1 Z4 1)⟩,⟨(R Z888 u50 50),(R Z4816 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1649 96),(R Z5468 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2623,Z6850,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z174 68),Z3876,Z7595,(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),Z5087,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5677 u102 102) u124 124),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2843 117),Z7003,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4270 u39 39) u103 103),(R Z7759 u46 46),(R u65 Z428 65)⟩,⟨Z1235,Z5206,Z1235,Z1235⟩,⟨Z2184,Z5810,Z2184,Z2184⟩,⟨(R Z3078 u64 64),Z7135,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4578 u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1472,Z5333,Z1472,Z1472⟩,⟨Z2325,Z6742,Z2325,Z2325⟩,⟨Z3425,Z7301,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,Z7468,(R u65 Z26 65)⟩,⟨Z938,(R (R (R Z4852 u39 39) u78 78) u103 103),Z938,Z938⟩,⟨(R Z1735 u50 50),(R (R Z5500 u91 91) u124 124),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2666,Z6886,Z2666,Z2666⟩⟩,⟨⟨Z242,(R (R Z4002 u78 78) u102 102),Z7645,Z242⟩,⟨Z1107,Z5108,Z1107,Z1107⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R Z5710 u39 39) u103 103),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u57 Z2926 57),Z7055,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4338 u91 91),(R Z7799 u46 46),(R Z491 u78 78)⟩,⟨Z1310,Z5233,Z1310,Z1310⟩,⟨Z2222,(R Z5866 u124 124),Z2222,Z2222⟩,⟨(R u128 Z3197 128),Z7182,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4721 u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1508,(R (R Z5368 u39 39) u103 103),Z1508,Z1508⟩,⟨(R (R Z2400 u78 78) u102 102),Z6768,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3503,Z7347,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3787,Z7506,Z88⟩,⟨(R u4 Z984 4),(R (R Z4880 u78 78) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1813 u103 103),(R (R Z5537 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2731 53),Z6923,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4132 u91 91),(R Z7675 u47 47),(R Z330 u103 103)⟩,⟨Z1134,(R (R Z5146 u39 39) u103 103),Z1134,Z1134⟩,⟨(R u121 Z2119 121),(R (R Z5733 u39 39) u103 103),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z7077,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4414,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1337,Z5276,Z1337,Z1337⟩,⟨Z2241,Z6509,Z2241,Z2241⟩,⟨Z3263,Z7221,Z3263,Z3263⟩⟩,⟨⟨(R u79 Z751 79),(R Z4766 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 Z1541 96),Z5401,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2481,(R Z6789 u46 46),Z2481,Z2481⟩,⟨Z3570,(R Z7389 u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3833,(R Z7562 u46 46),(R u4 Z157 4)⟩,⟨(R u53 Z1027 53),Z5065,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),Z5570,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6961,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4194 u91 91),(R Z7719 u46 46),(R u68 Z371 68)⟩,⟨Z1178,Z5170,Z1178,Z1178⟩,⟨Z2164,Z5769,Z2164,Z2164⟩,⟨(R u57 Z3003 57),Z7112,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4519 u39 39) u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1398,Z5306,Z1398,Z1398⟩,⟨Z2272,Z6719,Z2272,Z2272⟩,⟨Z3357,Z7259,Z3357,Z3357⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4796 u78 78) u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1588 96),(R (R Z5446 u91 91) u102 102),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2502,Z6823,Z2502,Z2502⟩,⟨Z3606,(R Z7419 u46 46),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3675,Z7448,(R u1 Z9 1)⟩,⟨(R u114 Z899 114),(R (R Z4823 u78 78) u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u96 Z1653 96),(R Z5476 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2644,Z6857,Z2644,Z2644⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R Z7619 u46 46),(R u1 Z186 1)⟩,⟨Z1087,(R Z5092 u91 91),Z1087,Z1087⟩,⟨(R Z1946 u46 46),(R Z5682 u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u56 Z2878 56),(R Z7023 u46 46),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z440,Z4287,(R Z7766 u47 47),Z440⟩,⟨(R u121 Z1268 121),(R (R (R Z5211 u39 39) u91 91) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2188,Z5818,Z2188,Z2188⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7143,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z657,Z4591,Z657,Z657⟩,⟨Z1479,(R (R (R Z5352 u39 39) u102 102) u103 103),Z1479,Z1479⟩,⟨Z2342,Z6748,Z2342,Z2342⟩,⟨Z3456,Z7305,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7474,(R u65 Z31 65)⟩,⟨Z956,(R (R (R Z4858 u39 39) u78 78) u103 103),Z956,Z956⟩,⟨(R u114 Z1746 114),(R (R Z5507 u91 91) u124 124),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u56 Z2683 56),Z6891,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z250,(R (R Z4037 u78 78) u124 124),(R Z7649 u47 47),Z250⟩,⟨Z1115,(R (R (R Z5127 u39 39) u102 102) u103 103),Z1115,Z1115⟩,⟨Z2083,(R (R Z5716 u39 39) u103 103),Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z7059,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4364 u91 91),Z7810,(R Z515 u15 15)⟩,⟨Z1316,(R (R Z5255 u102 102) u124 124),Z1316,Z1316⟩,⟨Z2226,Z5993,Z2226,Z2226⟩,⟨Z3204,Z7191,Z3204,Z3204⟩⟩,⟨⟨(R u79 Z738 79),(R Z4728 u124 124),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1518,Z5375,Z1518,Z1518⟩,⟨(R u79 Z2437 79),Z6774,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3531,Z7356,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3803,Z7513,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z4887 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,Z5542,Z1818,Z1818⟩,⟨(R u117 Z2737 117),Z6934,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4144 u102 102),(R Z7683 u46 46),(R u4 Z340 4)⟩,⟨Z1146,(R Z5154 u124 124),Z1146,Z1146⟩,⟨(R u121 Z2126 121),(R (R (R Z5744 u39 39) u103 103) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2953 57),Z7084,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4471 u39 39) u102 102) u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1342,(R Z5282 u124 124),Z1342,Z1342⟩,⟨Z2248,Z6547,Z2248,Z2248⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z7228,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4776 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1564,(R Z5415 u124 124),Z1564,Z1564⟩,⟨Z2487,Z6796,Z2487,Z2487⟩,⟨Z3582,Z7401,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R Z7574 u46 46),(R u68 Z162 68)⟩,⟨(R u53 Z1036 53),Z5071,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1859 68),Z5586,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2762 53),(R Z6968 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4210 u39 39) u103 103),(R Z7728 u46 46),(R u68 Z379 68)⟩,⟨Z1182,Z5177,Z1182,Z1182⟩,⟨Z2171,Z5782,Z2171,Z2171⟩,⟨(R u57 Z3013 57),Z7119,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z606,(R (R Z4536 u39 39) u103 103),Z606,Z606⟩,⟨Z1410,(R Z5313 u91 91),Z1410,Z1410⟩,⟨Z2290,Z6726,Z2290,Z2290⟩,⟨Z3376,Z7272,Z3376,Z3376⟩⟩,⟨⟨Z811,(R (R (R Z4801 u78 78) u91 91) u102 102),Z811,Z811⟩,⟨(R u79 Z1595 79),(R (R Z5452 u91 91) u102 102),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u114 Z2597 114),Z6830,(R u114 Z2597 114),(R u114 Z2597 114)⟩,⟨Z3613,Z7425,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z7455,(R u1 Z15 1)⟩,⟨(R u114 Z908 114),(R (R Z4840 u78 78) u102 102),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1689 65),(R Z5481 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6864,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z208 65),Z3884,(R Z7628 u46 46),(R u65 Z208 65)⟩,⟨Z1095,(R Z5097 u91 91),Z1095,Z1095⟩,⟨Z2030,(R Z5691 u102 102),Z2030,Z2030⟩,⟨(R (R u56 Z2885 56) u64 64),Z7038,(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨Z461,(R Z4314 u91 91),(R Z7784 u47 47),Z461⟩,⟨(R u121 Z1280 121),(R Z5215 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z5830,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7163 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z664,Z4614,Z664,Z664⟩,⟨Z1496,(R Z5358 u102 102),Z1496,Z1496⟩,⟨Z2347,Z6754,Z2347,Z2347⟩,⟨Z3472,(R Z7329 u47 47),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3758,(R Z7479 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u91 91),(R Z4868 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1773,(R Z5525 u102 102),Z1773,Z1773⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6897 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4043 u78 78),(R Z7657 u47 47),(R (R Z280 u78 78) u102 102)⟩,⟨Z1122,(R (R Z5135 u102 102) u124 124),Z1122,Z1122⟩,⟨(R u57 Z2093 57),(R (R (R Z5722 u39 39) u103 103) u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2935 121),Z7066,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4368 u91 91),Z7835,(R u79 Z520 79)⟩,⟨Z1322,(R (R Z5260 u39 39) u103 103),Z1322,Z1322⟩,⟨Z2233,Z6313,Z2233,Z2233⟩,⟨(R Z3233 u64 64),Z7196,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4753 u78 78) u91 91),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 Z1527 96),Z5383,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u79 Z2446 79),Z6780,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3545,Z7360,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3823,Z7525,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4897 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z5552,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),Z6939,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4163,(R Z7693 u46 46),(R u4 Z347 4)⟩,⟨Z1155,Z5158,Z1155,Z1155⟩,⟨Z2140,(R (R (R Z5751 u39 39) u103 103) u124 124),Z2140,Z2140⟩,⟨(R u121 Z2979 121),Z7089,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4484 u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1347,Z5287,Z1347,Z1347⟩,⟨Z2259,(R Z6585 u46 46),Z2259,Z2259⟩,⟨Z3331,Z7238,Z3331,Z3331⟩⟩,⟨⟨Z771,(R Z4783 u78 78),Z771,Z771⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5420 u39 39) u91 91) u103 103),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2493,Z6807,Z2493,Z2493⟩,⟨Z3589,(R Z7408 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3861,Z7582,(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),(R Z5076 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),(R (R (R Z5656 u39 39) u102 102) u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2788 117),(R Z6979 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4222,(R Z7737 u46 46),(R u1 Z392 1)⟩,⟨(R u56 Z1198 56),Z5192,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2176,Z5791,Z2176,Z2176⟩,⟨(R u121 Z3037 121),(R Z7125 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z619,(R (R Z4546 u39 39) u103 103),Z619,Z619⟩,⟨(R u96 Z1431 96),(R Z5320 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2294 u124 124),Z6733,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3388,Z7281,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4805 u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1638 96),(R (R (R Z5456 u39 39) u91 91) u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u114 Z2601 114),(R Z6835 u46 46),(R u114 Z2601 114),(R u114 Z2601 114)⟩,⟨Z3633,(R Z7431 u47 47),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,Z7461,(R u65 Z21 65)⟩,⟨Z926,(R (R Z4848 u78 78) u102 102),Z926,Z926⟩,⟨(R u65 Z1700 65),(R Z5487 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u113 113),(R Z6871 u47 47),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3978 u78 78),(R Z7640 u47 47),(R u65 Z218 65)⟩,⟨Z1100,(R Z5103 u102 102),Z1100,Z1100⟩,⟨(R u56 Z2047 56),(R (R Z5706 u102 102) u124 124),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2918 57),Z7047,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z476,(R (R (R Z4326 u39 39) u91 91) u103 103),(R (R Z7791 u46 46) u47 47),Z476⟩,⟨Z1300,(R Z5221 u91 91),Z1300,Z1300⟩,⟨Z2216,Z5837,Z2216,Z2216⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7170 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4638 u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1500,(R (R Z5363 u39 39) u103 103),Z1500,Z1500⟩,⟨(R (R Z2396 u78 78) u102 102),Z6762,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3493,(R Z7339 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3762,(R Z7484 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R Z4874 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1790 u39 39),(R (R Z5532 u39 39) u103 103),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2725 53),Z6910,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4047 u78 78),Z7665,(R Z304 u39 39)⟩,⟨Z1126,(R (R Z5140 u39 39) u103 103),Z1126,Z1126⟩,⟨(R u57 Z2102 57),(R (R Z5727 u39 39) u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2941 121),Z7071,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4382,(R Z7844 u46 46),(R Z543 u91 91)⟩,⟨Z1330,(R (R Z5266 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2237,Z6453,Z2237,Z2237⟩,⟨(R u128 Z3243 128),Z7209,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4758 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1533,Z5392,Z1533,Z1533⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6784,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3550,(R Z7384 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3829,(R Z7536 u47 47),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R Z5058 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),Z5559,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),Z6944,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4184,(R Z7701 u46 46),(R u68 Z361 68)⟩,⟨Z1172,Z5164,Z1172,Z1172⟩,⟨(R Z2159 u46 46),Z5760,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2999,(R Z7103 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4513 u39 39) u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1364,Z5293,Z1364,Z1364⟩,⟨Z2267,(R Z6660 u46 46),Z2267,Z2267⟩,⟨Z3351,Z7251,Z3351,Z3351⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4789 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1581 96),(R Z5429 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 Z2497 128),(R Z6814 u46 46),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3595,Z7413,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3868,Z7591,(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),Z5080,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1888 53),(R (R (R Z5662 u39 39) u102 102) u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6995,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4252,Z7754,(R u65 Z421 65)⟩,⟨(R u96 Z1216 96),(R (R Z5197 u39 39) u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2180,Z5800,Z2180,Z2180⟩,⟨Z3072,Z7131,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4551 u39 39) u103 103),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1455,(R Z5326 u91 91),Z1455,Z1455⟩,⟨(R (R Z2319 u46 46) u47 47),Z6737,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3418,Z7295,Z3418,Z3418⟩⟩,⟨⟨(R Z859 u113 113),(R (R Z4811 u78 78) u91 91),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 Z1644 96),(R (R (R Z5462 u39 39) u91 91) u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6843,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,⟨Z3644,Z7438,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,Z7445,(R u1 Z5 1)⟩,⟨Z891,(R Z4817 u78 78),Z891,Z891⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5470 u91 91) u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2634,(R Z6852 u46 46),Z2634,Z2634⟩⟩,⟨⟨Z175,Z3877,Z7599,Z175⟩,⟨(R u117 Z1069 117),(R Z5088 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,(R Z5678 u102 102),Z1931,Z1931⟩,⟨(R u117 Z2845 117),(R Z7005 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4274,(R Z7760 u47 47),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z5207,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2185,(R Z5814 u124 124),Z2185,Z2185⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7139,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z653,Z4582,Z653,Z653⟩,⟨Z1473,(R Z5337 u124 124),Z1473,Z1473⟩,⟨Z2328,(R Z6744 u46 46),Z2328,Z2328⟩,⟨Z3427,Z7302,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,Z7469,(R u65 Z28 65)⟩,⟨Z941,(R (R (R Z4854 u39 39) u78 78) u103 103),Z941,Z941⟩,⟨(R Z1736 u50 50),(R Z5501 u91 91),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u56 Z2671 56),Z6887,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z243,(R (R (R Z4008 u39 39) u78 78) u103 103),Z7646,Z243⟩,⟨Z1108,(R Z5112 u124 124),Z1108,Z1108⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z5712 u39 39) u103 103),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u57 Z2927 57),Z7056,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4340 u91 91),Z7801,(R Z492 u78 78)⟩,⟨Z1311,Z5234,Z1311,Z1311⟩,⟨Z2223,(R Z5867 u124 124),Z2223,Z2223⟩,⟨(R u128 Z3198 128),(R Z7184 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4722 u124 124),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1509,(R (R (R Z5370 u39 39) u103 103) u124 124),Z1509,Z1509⟩,⟨Z2428,Z6769,Z2428,Z2428⟩,⟨Z3527,(R Z7349 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3789,(R Z7508 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R Z4881 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1814 u103 103),(R (R (R Z5539 u39 39) u103 103) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2732 53),Z6926,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z4134,Z7676,Z334⟩,⟨Z1135,(R (R Z5147 u39 39) u103 103),Z1135,Z1135⟩,⟨(R u121 Z2121 121),(R (R (R Z5735 u39 39) u103 103) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2949 57),(R Z7078 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4416,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1338,Z5277,Z1338,Z1338⟩,⟨Z2242,(R Z6517 u46 46),Z2242,Z2242⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7222,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4767 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1544,Z5402,Z1544,Z1544⟩,⟨(R u128 Z2483 128),(R Z6790 u47 47),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3575,(R (R Z7392 u46 46) u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3835,Z7567,(R u4 Z158 4)⟩,⟨(R u53 Z1030 53),Z5066,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1853 68),Z5571,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6964,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4196 u91 91),(R Z7720 u47 47),(R u68 Z372 68)⟩,⟨Z1179,Z5171,Z1179,Z1179⟩,⟨Z2166,Z5772,Z2166,Z2166⟩,⟨(R u57 Z3010 57),(R Z7114 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4520 u39 39) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1403,(R Z5310 u124 124),Z1403,Z1403⟩,⟨Z2273,Z6720,Z2273,Z2273⟩,⟨Z3359,(R Z7261 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4797 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R Z5447 u91 91) u102 102),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6825 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3609,Z7421,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R Z7449 u46 46),(R u1 Z12 1)⟩,⟨Z901,(R Z4824 u78 78),Z901,Z901⟩,⟨Z1659,(R (R Z5478 u91 91) u124 124),Z1659,Z1659⟩,⟨Z2645,Z6858,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z202 65),Z3881,(R Z7620 u47 47),(R u65 Z202 65)⟩,⟨Z1088,(R Z5093 u91 91),Z1088,Z1088⟩,⟨(R Z1948 u46 46),(R (R Z5684 u102 102) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z7024 u47 47),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨Z446,Z4306,Z7771,Z446⟩,⟨(R u121 Z1270 121),(R Z5212 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z5821,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7154 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z658,Z4593,Z658,Z658⟩,⟨Z1481,(R Z5353 u102 102),Z1481,Z1481⟩,⟨Z2344,Z6749,Z2344,Z2344⟩,⟨Z3469,(R Z7316 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7475 u46 46),(R u65 Z32 65)⟩,⟨(R Z964 u91 91),(R (R Z4865 u78 78) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u114 Z1752 114),(R Z5508 u91 91),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u56 Z2684 56),Z6892,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4039 u78 78) u124 124),Z7650,(R Z275 u78 78)⟩,⟨Z1119,(R Z5128 u102 102),Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R (R Z5717 u39 39) u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),Z7062,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z517,(R Z4365 u91 91),(R Z7828 u46 46),Z517⟩,⟨Z1317,(R Z5257 u102 102),Z1317,Z1317⟩,⟨Z2228,(R Z6016 u46 46),Z2228,Z2228⟩,⟨Z3209,Z7192,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z740 79),Z4730,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1519,Z5377,Z1519,Z1519⟩,⟨Z2439,(R Z6775 u46 46),Z2439,Z2439⟩,⟨Z3534,Z7357,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3805,Z7516,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4888 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),Z5544,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),Z6935,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4146 u39 39) u103 103),Z7688,(R u4 Z341 4)⟩,⟨Z1151,Z5155,Z1151,Z1151⟩,⟨(R u121 Z2128 121),(R (R Z5745 u39 39) u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2956 57),Z7085,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4472 u39 39) u102 102) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1343,Z5283,Z1343,Z1343⟩,⟨Z2252,Z6549,Z2252,Z2252⟩,⟨Z3317,Z7232,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z756 79),(R Z4777 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1566,(R Z5416 u124 124),Z1566,Z1566⟩,⟨(R u128 Z2488 128),Z6800,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3583,Z7402,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3858,(R Z7575 u47 47),(R u68 Z163 68)⟩,⟨(R u53 Z1038 53),Z5072,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),(R (R (R Z5653 u39 39) u102 102) u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2763 53),Z6972,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z384,(R (R Z4212 u39 39) u103 103),(R Z7730 u47 47),Z384⟩,⟨(R u56 Z1186 56),Z5186,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2173,(R Z5787 u124 124),Z2173,Z2173⟩,⟨(R u57 Z3014 57),Z7122,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z607,(R (R (R Z4541 u39 39) u103 103) u124 124),Z607,Z607⟩,⟨(R Z1415 u32 32),(R (R Z5315 u91 91) u102 102),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2291 u124 124),(R Z6727 u46 46),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3378,Z7278,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4802 u39 39) u78 78) u91 91) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1599 79),(R (R Z5453 u91 91) u102 102),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u114 Z2598 114),Z6831,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3620,Z7428,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,Z7456,(R u1 Z16 1)⟩,⟨Z911,(R (R Z4842 u78 78) u102 102),Z911,Z911⟩,⟨(R u65 Z1692 65),(R Z5483 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,(R Z6865 u46 46),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3885,Z7633,(R u65 Z212 65)⟩,⟨Z1097,(R (R Z5099 u91 91) u124 124),Z1097,Z1097⟩,⟨(R u56 Z2042 56),(R Z5692 u102 102),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2914 57),Z7041,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z462,(R (R Z4321 u91 91) u102 102),Z7785,Z462⟩,⟨(R Z1282 u91 91),(R Z5217 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2210 u47 47),Z5831,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3158,(R Z7164 u47 47),Z3158,Z3158⟩⟩,⟨⟨Z666,Z4616,Z666,Z666⟩,⟨Z1497,(R (R Z5360 u102 102) u124 124),Z1497,Z1497⟩,⟨Z2375,Z6755,Z2375,Z2375⟩,⟨Z3488,Z7333,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3759,(R Z7480 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u91 91),(R Z4869 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1787 u39 39),(R (R Z5529 u102 102) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2721 53),Z6902,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,(R Z4044 u78 78),Z7661,Z281⟩,⟨Z1123,(R Z5136 u102 102),Z1123,Z1123⟩,⟨(R u57 Z2095 57),(R (R Z5723 u39 39) u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),Z7068,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z523,(R Z4374 u102 102),(R (R Z7837 u46 46) u47 47),Z523⟩,⟨Z1326,(R (R Z5261 u39 39) u103 103),Z1326,Z1326⟩,⟨Z2234,Z6329,Z2234,Z2234⟩,⟨(R (R Z3234 u47 47) u64 64),Z7197,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4754 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 Z1528 96),Z5388,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2448 u103 103),Z6781,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3546,(R Z7366 u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3826,(R Z7528 u47 47),(R u4 Z147 4)⟩,⟨(R u68 Z1008 68),(R (R Z4901 u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),(R Z5556 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z6940,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4164,(R Z7694 u47 47),(R u4 Z351 4)⟩,⟨Z1158,Z5160,Z1158,Z1158⟩,⟨Z2151,(R (R Z5752 u39 39) u103 103),Z2151,Z2151⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7093,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4502 u102 102) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1349,(R Z5289 u124 124),Z1349,Z1349⟩,⟨Z2261,(R Z6589 u47 47),Z2261,Z2261⟩,⟨Z3337,Z7242,Z3337,Z3337⟩⟩,⟨⟨Z773,(R Z4785 u78 78),Z773,Z773⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5423 u91 91),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u128 Z2494 128),Z6808,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3591,Z7409,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3862,(R Z7584 u46 46),(R u68 Z167 68)⟩,⟨(R u117 Z1053 117),(R (R Z5077 u39 39) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,(R (R (R Z5658 u39 39) u102 102) u103 103),Z1871,Z1871⟩,⟨Z2806,Z6982,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),Z4234,(R Z7738 u47 47),(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),(R Z5193 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2177,Z5794,Z2177,Z2177⟩,⟨(R u121 Z3039 121),Z7126,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4548 u39 39) u103 103),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1432 96),(R Z5322 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2295,Z6734,Z2295,Z2295⟩,⟨Z3412,(R Z7283 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4806 u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5457 u39 39) u91 91) u103 103),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u114 Z2602 114),Z6839,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3637,Z7432,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,Z7462,(R u65 Z22 65)⟩,⟨Z928,(R (R (R Z4849 u39 39) u78 78) u103 103),Z928,Z928⟩,⟨(R Z1706 u113 113),(R Z5489 u91 91),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R Z2661 u113 113),(R Z6874 u46 46),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3989 u78 78) u91 91),Z7641,(R u65 Z219 65)⟩,⟨Z1101,(R (R Z5104 u39 39) u103 103),Z1101,Z1101⟩,⟨(R u56 Z2050 56),(R Z5707 u102 102),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z2920 57),(R Z7049 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z482,(R (R (R Z4327 u39 39) u91 91) u103 103),(R Z7792 u46 46),Z482⟩,⟨Z1301,(R (R Z5224 u39 39) u103 103),Z1301,Z1301⟩,⟨Z2219,Z5845,Z2219,Z2219⟩,⟨(R (R Z3182 u46 46) u64 64),Z7173,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4640 u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1505,(R (R Z5364 u39 39) u103 103),Z1505,Z1505⟩,⟨(R Z2397 u78 78),Z6764,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3495,(R Z7340 u47 47),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3763,(R Z7486 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R Z4875 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1793,(R (R Z5533 u39 39) u103 103),Z1793,Z1793⟩,⟨(R u53 Z2726 53),Z6911,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4048 u78 78),Z7667,(R (R Z306 u15 15) u39 39)⟩,⟨Z1127,(R (R Z5141 u39 39) u103 103),Z1127,Z1127⟩,⟨(R u121 Z2112 121),(R (R (R Z5729 u39 39) u103 103) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2944 121),Z7072,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,Z4390,(R Z7846 u47 47),Z546⟩,⟨Z1331,(R (R Z5267 u39 39) u103 103),Z1331,Z1331⟩,⟨Z2238,Z6456,Z2238,Z2238⟩,⟨(R u128 Z3245 128),Z7216,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4761 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1535,(R Z5394 u124 124),Z1535,Z1535⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6786,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3563,(R Z7385 u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3830,Z7540,(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),Z5059,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5563 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z6946,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4186,(R Z7702 u47 47),(R u68 Z365 68)⟩,⟨Z1174,Z5165,Z1174,Z1174⟩,⟨(R Z2161 u46 46),Z5761,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3000 57),Z7107,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4514 u39 39) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1367,Z5296,Z1367,Z1367⟩,⟨Z2268,(R Z6673 u46 46),Z2268,Z2268⟩,⟨Z3352,Z7252,Z3352,Z3352⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4790 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5430 u91 91),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2498,Z6819,Z2498,Z2498⟩,⟨Z3596,Z7414,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3873,Z7592,(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),Z5081,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1891 53),(R Z5663 u102 102),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2817 53),Z6996,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4254 u91 91),(R Z7755 u46 46),(R u65 Z422 65)⟩,⟨(R u96 Z1219 96),Z5198,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2181,Z5801,Z2181,Z2181⟩,⟨(R Z3073 u64 64),Z7132,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4552 u39 39) u103 103),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1469,(R (R Z5329 u39 39) u103 103),Z1469,Z1469⟩,⟨(R Z2320 u46 46),Z6738,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3420,Z7296,Z3420,Z3420⟩⟩,⟨⟨Z864,(R (R Z4812 u78 78) u91 91),Z864,Z864⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R (R Z5463 u39 39) u91 91) u103 103),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z6844 u46 46),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,⟨Z3645,Z7439,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,Z7446,(R u1 Z7 1)⟩,⟨Z895,(R Z4818 u78 78),Z895,Z895⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5472 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2635,(R Z6853 u47 47),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z176 1),Z3878,(R Z7601 u46 46),(R u1 Z176 1)⟩,⟨Z1070,(R (R Z5090 u91 91) u102 102),Z1070,Z1070⟩,⟨Z1937,(R Z5679 u102 102),Z1937,Z1937⟩,⟨(R u117 Z2847 117),(R Z7006 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4282,(R (R Z7763 u46 46) u47 47),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5208 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,(R Z5815 u124 124),Z2186,Z2186⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7141 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z654,Z4586,Z654,Z654⟩,⟨Z1476,Z5338,Z1476,Z1476⟩,⟨Z2330,(R Z6745 u47 47),Z2330,Z2330⟩,⟨Z3428,(R Z7303 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7470 u46 46),(R u65 Z29 65)⟩,⟨Z944,(R (R (R (R Z4856 u39 39) u78 78) u103 103) u124 124),Z944,Z944⟩,⟨(R Z1738 u50 50),(R Z5502 u91 91),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u56 Z2672 56),Z6888,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z248,(R Z4010 u78 78),Z7647,Z248⟩,⟨Z1110,Z5113,Z1110,Z1110⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z5714 u39 39) u103 103) u124 124),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z2928 57),Z7057,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z493,(R (R Z4358 u91 91) u124 124),Z7803,Z493⟩,⟨Z1312,(R (R (R Z5247 u39 39) u102 102) u103 103),Z1312,Z1312⟩,⟨Z2224,Z5868,Z2224,Z2224⟩,⟨(R u128 Z3199 128),Z7189,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4723 u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1510,(R (R Z5371 u39 39) u103 103),Z1510,Z1510⟩,⟨(R u79 Z2431 79),Z6770,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3528,(R Z7350 u47 47),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3792,(R Z7509 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z4882 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1815,(R (R Z5540 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u53 Z2735 53),(R Z6929 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4136,(R Z7678 u46 46),(R u4 Z335 4)⟩,⟨Z1137,Z5148,Z1137,Z1137⟩,⟨(R u121 Z2123 121),(R (R Z5736 u39 39) u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2950 57),(R Z7079 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4420,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1339,Z5278,Z1339,Z1339⟩,⟨Z2243,(R Z6519 u46 46),Z2243,Z2243⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7223 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4769 u78 78) u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1551 u78 78),Z5410,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2485,Z6791,Z2485,Z2485⟩,⟨Z3579,Z7399,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,Z7568,(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z5068,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R Z5584 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6966,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u68 Z373 68),Z4198,(R Z7723 u46 46),(R u68 Z373 68)⟩,⟨Z1180,Z5173,Z1180,Z1180⟩,⟨Z2167,Z5773,Z2167,Z2167⟩,⟨(R u57 Z3011 57),(R Z7115 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z595,(R (R Z4522 u39 39) u103 103),Z595,Z595⟩,⟨Z1404,(R Z5311 u124 124),Z1404,Z1404⟩,⟨Z2275,Z6722,Z2275,Z2275⟩,⟨Z3373,Z7266,Z3373,Z3373⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4798 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u79 Z1593 79),(R (R Z5449 u91 91) u102 102),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6826 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3610,Z7423,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R Z7450 u47 47),(R u1 Z13 1)⟩,⟨(R u114 Z903 114),(R Z4825 u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u1 Z1663 1),(R Z5479 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z6861,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z206 65),Z3882,(R Z7623 u46 46),(R u65 Z206 65)⟩,⟨Z1090,(R Z5094 u91 91),Z1090,Z1090⟩,⟨(R Z1949 u46 46),(R Z5685 u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u56 Z2881 56) u64 64),Z7025,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨Z453,Z4308,Z7776,Z453⟩,⟨(R u121 Z1271 121),(R Z5213 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,Z5822,Z2191,Z2191⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7159 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z660,Z4595,Z660,Z660⟩,⟨Z1487,(R Z5355 u102 102),Z1487,Z1487⟩,⟨Z2345,Z6752,Z2345,Z2345⟩,⟨Z3470,Z7323,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R Z7476 u47 47),(R u65 Z33 65)⟩,⟨Z966,(R Z4866 u78 78),Z966,Z966⟩,⟨(R Z1760 u102 102),(R (R (R Z5521 u39 39) u102 102) u103 103),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u114 Z2695 114),Z6895,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4041 u78 78),Z7654,(R (R Z276 u78 78) u102 102)⟩,⟨Z1120,(R Z5130 u102 102),Z1120,Z1120⟩,⟨(R u57 Z2089 57),(R (R Z5718 u39 39) u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),(R Z7064 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4366 u91 91),(R Z7833 u46 46),(R Z518 u15 15)⟩,⟨Z1319,(R (R Z5258 u39 39) u103 103),Z1319,Z1319⟩,⟨Z2230,(R Z6153 u46 46),Z2230,Z2230⟩,⟨Z3211,Z7193,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z741 79),Z4732,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1520,(R Z5379 u124 124),Z1520,Z1520⟩,⟨(R u79 Z2440 79),(R Z6776 u47 47),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3540,(R Z7358 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3806,(R Z7518 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4895 u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z5548 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),Z6936,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4150,Z7691,(R u4 Z345 4)⟩,⟨Z1153,Z5156,Z1153,Z1153⟩,⟨Z2131,(R (R Z5746 u39 39) u103 103),Z2131,Z2131⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7086,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4478 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1344,Z5284,Z1344,Z1344⟩,⟨Z2254,(R Z6553 u46 46),Z2254,Z2254⟩,⟨Z3323,(R Z7234 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4781 u78 78) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1568,Z5417,Z1568,Z1568⟩,⟨Z2491,(R Z6802 u46 46),Z2491,Z2491⟩,⟨Z3585,Z7405,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3859,Z7576,(R u68 Z164 68)⟩,⟨(R u53 Z1039 53),(R Z5073 u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1862 68),(R (R (R Z5654 u39 39) u102 102) u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z6976,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z387,Z4214,Z7735,Z387⟩,⟨(R u56 Z1189 56),(R Z5190 u124 124),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2174,Z5788,Z2174,Z2174⟩,⟨(R u57 Z3015 57),Z7123,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z609,(R (R (R Z4542 u39 39) u103 103) u124 124),Z609,Z609⟩,⟨(R Z1419 u32 32),(R (R (R Z5316 u39 39) u91 91) u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2292 u124 124),Z6731,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3382,(R Z7279 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4803 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R (R Z5454 u39 39) u91 91) u103 103),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u114 Z2599 114),Z6833,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3625,Z7429,Z3625,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z7457 u46 46),(R u1 Z18 1)⟩,⟨Z917,(R (R (R Z4846 u78 78) u102 102) u124 124),Z917,Z917⟩,⟨(R u65 Z1694 65),(R (R Z5485 u91 91) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6869,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3886,Z7637,(R u65 Z213 65)⟩,⟨Z1098,(R Z5100 u91 91),Z1098,Z1098⟩,⟨(R u56 Z2044 56),(R Z5701 u102 102),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2916 57),Z7042,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z464,(R (R Z4322 u91 91) u102 102),(R Z7787 u46 46),Z464⟩,⟨Z1288,(R (R Z5219 u91 91) u124 124),Z1288,Z1288⟩,⟨(R Z2212 u47 47),(R Z5835 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7167 u46 46) u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z669,Z4622,Z669,Z669⟩,⟨Z1498,(R Z5361 u102 102),Z1498,Z1498⟩,⟨Z2377,Z6759,Z2377,Z2377⟩,⟨Z3489,Z7334,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3760,Z7481,(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R Z4871 u78 78),Z970,Z970⟩,⟨(R Z1788 u39 39),(R Z5530 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2722 53),Z6904,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4045 u78 78),Z7662,(R Z302 u15 15)⟩,⟨Z1124,(R Z5137 u102 102),Z1124,Z1124⟩,⟨(R u57 Z2097 57),(R (R Z5724 u39 39) u103 103),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2938 121),Z7069,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4378 u39 39) u103 103),(R Z7838 u46 46),(R u79 Z526 79)⟩,⟨Z1328,(R (R Z5263 u39 39) u103 103),Z1328,Z1328⟩,⟨Z2235,(R Z6333 u46 46),Z2235,Z2235⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7198 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4756 u78 78) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 Z1530 96),Z5389,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2454,Z6782,Z2454,Z2454⟩,⟨Z3547,(R Z7367 u47 47),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3827,Z7533,(R u4 Z150 4)⟩,⟨(R u68 Z1010 68),(R (R Z4902 u78 78) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),Z5557,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z6941,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4178 u124 124),Z7695,(R u4 Z352 4)⟩,⟨Z1161,(R Z5162 u124 124),Z1161,Z1161⟩,⟨(R Z2157 u46 46),Z5756,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7097,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4510 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,Z5290,Z1358,Z1358⟩,⟨Z2264,Z6653,Z2264,Z2264⟩,⟨Z3339,(R Z7244 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4787 u78 78) u102 102),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5424 u91 91),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2495,Z6809,Z2495,Z2495⟩,⟨Z3593,Z7411,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3864,Z7586,(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),Z5078,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1877 53),(R (R (R (R Z5660 u39 39) u102 102) u103 103) u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6986,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4242 u124 124),Z7742,(R u65 Z415 65)⟩,⟨(R u96 Z1210 96),Z5194,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2178,Z5795,Z2178,Z2178⟩,⟨(R (R Z3050 u91 91) u124 124),Z7128,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4549 u39 39) u103 103),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5324 u91 91) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6735,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3413,(R Z7290 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4808 u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5459 u39 39) u91 91) u103 103),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6840,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,⟨Z3641,Z7434,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,Z7463,(R u65 Z24 65)⟩,⟨Z932,(R (R (R Z4850 u39 39) u78 78) u103 103),Z932,Z932⟩,⟨Z1712,(R Z5492 u91 91),Z1712,Z1712⟩,⟨(R Z2663 u113 113),(R (R Z6878 u46 46) u47 47),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z225,(R (R Z3990 u78 78) u91 91),Z7643,Z225⟩,⟨Z1102,Z5105,Z1102,Z1102⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R Z5708 u39 39) u103 103),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u57 Z2921 57),Z7051,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4328 u39 39) u91 91) u103 103),(R Z7794 u47 47),(R Z487 u78 78)⟩,⟨Z1302,Z5228,Z1302,Z1302⟩,⟨Z2220,(R Z5851 u124 124),Z2220,Z2220⟩,⟨(R Z3183 u46 46),Z7178,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z732 79),Z4648,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1506,(R (R Z5365 u39 39) u103 103),Z1506,Z1506⟩,⟨(R (R Z2398 u78 78) u102 102),Z6766,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3498,Z7343,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3784,Z7501,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z4876 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,(R (R Z5534 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u53 Z2728 53),Z6919,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z310,Z4126,Z7673,Z310⟩,⟨Z1128,(R (R Z5143 u39 39) u103 103),Z1128,Z1128⟩,⟨(R u121 Z2115 121),(R (R Z5730 u39 39) u103 103),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7073,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4392,(R (R Z7849 u46 46) u47 47),(R u4 Z548 4)⟩,⟨Z1335,Z5268,Z1335,Z1335⟩,⟨Z2239,Z6469,Z2239,Z2239⟩,⟨(R u128 Z3246 128),Z7217,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4763 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u96 Z1537 96),Z5395,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6787,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3564,Z7386,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3831,(R Z7553 u46 46),(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),(R Z5061 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),Z5564,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6959,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4188,Z7707,(R u68 Z366 68)⟩,⟨Z1176,Z5167,Z1176,Z1176⟩,⟨(R Z2162 u46 46),(R Z5765 u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3001 57),Z7108,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4517 u39 39) u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,Z5297,Z1394,Z1394⟩,⟨Z2269,Z6716,Z2269,Z2269⟩,⟨Z3353,(R Z7253 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4791 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1583 96),(R (R (R (R Z5443 u39 39) u91 91) u102 102) u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2499 128),Z6820,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3602,Z7417,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3874,(R Z7593 u46 46),(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),(R Z5085 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R Z5671 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),(R Z6997 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4266 u102 102),(R Z7756 u47 47),(R u65 Z424 65)⟩,⟨(R u96 Z1222 96),Z5201,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2182,(R Z5808 u124 124),Z2182,Z2182⟩,⟨(R Z3074 u64 64),(R Z7133 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z644,Z4561,Z644,Z644⟩,⟨Z1470,Z5330,Z1470,Z1470⟩,⟨Z2322,Z6739,Z2322,Z2322⟩,⟨Z3422,Z7297,Z3422,Z3422⟩⟩,⟨⟨Z885,(R (R Z4814 u78 78) u102 102),Z885,Z885⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5464 u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z6845 u47 47),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,⟨Z3647,(R Z7440 u46 46),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3674,Z7447,(R u1 Z8 1)⟩,⟨(R u114 Z897 114),(R Z4819 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5474 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2639,Z6854,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z180 1),Z3879,(R Z7602 u47 47),(R u1 Z180 1)⟩,⟨Z1076,(R (R (R Z5091 u39 39) u91 91) u103 103),Z1076,Z1076⟩,⟨(R Z1945 u46 46),(R Z5680 u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7018 u46 46),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z436,Z4285,(R Z7764 u46 46),Z436⟩,⟨(R u57 Z1248 57),(R (R Z5210 u91 91) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z5816,Z2187,Z2187⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7142 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z655,Z4589,Z655,Z655⟩,⟨Z1478,Z5339,Z1478,Z1478⟩,⟨Z2334,Z6746,Z2334,Z2334⟩,⟨Z3430,(R Z7304 u47 47),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7472,(R u65 Z30 65)⟩,⟨Z947,(R (R (R Z4857 u39 39) u78 78) u103 103),Z947,Z947⟩,⟨(R u114 Z1741 114),(R (R Z5506 u91 91) u124 124),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u56 Z2673 56),Z6890,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z249,(R Z4011 u78 78),(R Z7648 u46 46),Z249⟩,⟨Z1114,Z5114,Z1114,Z1114⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5715 u39 39) u103 103),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u57 Z2929 57),Z7058,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4362 u91 91),Z7806,(R Z514 u15 15)⟩,⟨Z1313,(R Z5250 u102 102),Z1313,Z1313⟩,⟨Z2225,(R Z5872 u124 124),Z2225,Z2225⟩,⟨(R u128 Z3200 128),Z7190,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4726 u124 124),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1517,(R (R Z5372 u39 39) u103 103),Z1517,Z1517⟩,⟨(R u79 Z2434 79),Z6773,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3530,Z7353,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,Z7510,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z4884 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1816 u103 103),(R (R Z5541 u39 39) u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2736 53),Z6933,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4142 u102 102),(R (R Z7682 u46 46) u47 47),(R u4 Z339 4)⟩,⟨Z1140,Z5152,Z1140,Z1140⟩,⟨(R u121 Z2125 121),(R (R Z5737 u39 39) u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),Z7080,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4470 u39 39) u102 102) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1340,Z5280,Z1340,Z1340⟩,⟨Z2245,Z6545,Z2245,Z2245⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7225,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4773 u39 39) u78 78) u103 103),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1553,Z5411,Z1553,Z1553⟩,⟨(R u128 Z2486 128),Z6795,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3581,Z7400,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3841,Z7572,(R u68 Z161 68)⟩,⟨(R u53 Z1033 53),(R Z5070 u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1857 68),(R Z5585 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2761 53),(R Z6967 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4206 u102 102),(R (R Z7727 u46 46) u47 47),(R u68 Z378 68)⟩,⟨Z1181,Z5176,Z1181,Z1181⟩,⟨Z2169,Z5781,Z2169,Z2169⟩,⟨(R u57 Z3012 57),Z7118,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,(R (R Z4526 u39 39) u103 103),Z599,Z599⟩,⟨Z1409,Z5312,Z1409,Z1409⟩,⟨(R Z2289 u124 124),Z6725,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3375,Z7267,Z3375,Z3375⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4799 u78 78) u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1594,(R (R (R Z5451 u91 91) u102 102) u124 124),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6829,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3611,Z7424,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,Z7451,(R u1 Z14 1)⟩,⟨(R u114 Z905 114),(R (R (R (R Z4838 u39 39) u78 78) u102 102) u103 103),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1680,(R Z5480 u91 91),Z1680,Z1680⟩,⟨Z2647,Z6863,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z207 65),Z3883,(R (R Z7627 u46 46) u47 47),(R u65 Z207 65)⟩,⟨Z1093,(R Z5095 u91 91),Z1093,Z1093⟩,⟨(R Z1950 u46 46),(R Z5686 u102 102),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z7027 u46 46),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z459,Z4310,(R Z7783 u46 46),Z459⟩,⟨(R u121 Z1279 121),(R Z5214 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,(R Z5829 u124 124),Z2193,Z2193⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7160 u47 47),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z663,(R Z4610 u124 124),Z663,Z663⟩,⟨Z1495,(R Z5356 u102 102),Z1495,Z1495⟩,⟨Z2346,Z6753,Z2346,Z2346⟩,⟨Z3471,Z7326,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z7477,(R u65 Z34 65)⟩,⟨(R Z967 u91 91),(R Z4867 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1765,(R Z5524 u102 102),Z1765,Z1765⟩,⟨(R u114 Z2696 114),Z6896,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4042 u78 78),(R Z7656 u46 46),(R (R Z279 u78 78) u102 102)⟩,⟨Z1121,(R Z5131 u102 102),Z1121,Z1121⟩,⟨(R u57 Z2091 57),(R (R Z5720 u39 39) u103 103),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2934 121),(R Z7065 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4367 u91 91),(R Z7834 u47 47),(R Z519 u15 15)⟩,⟨Z1320,(R (R Z5259 u39 39) u103 103),Z1320,Z1320⟩,⟨Z2232,Z6301,Z2232,Z2232⟩,⟨(R (R Z3232 u47 47) u64 64),Z7194,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4752 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1526 u32 32),Z5380,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u79 Z2443 79),Z6777,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3543,(R Z7359 u47 47),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3809,Z7520,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4896 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),Z5550,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),Z6937,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4161,Z7692,(R u4 Z346 4)⟩,⟨Z1154,Z5157,Z1154,Z1154⟩,⟨Z2136,(R (R (R Z5750 u39 39) u103 103) u124 124),Z2136,Z2136⟩,⟨(R u121 Z2978 121),Z7087,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4482 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1346,Z5285,Z1346,Z1346⟩,⟨Z2256,Z6581,Z2256,Z2256⟩,⟨Z3325,(R Z7235 u47 47),Z3325,Z3325⟩⟩,⟨⟨Z758,(R Z4782 u78 78),Z758,Z758⟩,⟨Z1571,(R (R Z5419 u91 91) u102 102),Z1571,Z1571⟩,⟨(R u128 Z2492 128),(R Z6803 u47 47),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3586,(R Z7407 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3860,Z7578,(R u68 Z165 68)⟩,⟨(R u53 Z1041 53),Z5074,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),(R (R (R Z5655 u39 39) u102 102) u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z6978 u46 46),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4218,Z7736,(R u1 Z389 1)⟩,⟨(R u56 Z1192 56),(R Z5191 u124 124),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2175,Z5789,Z2175,Z2175⟩,⟨(R u121 Z3036 121),(R Z7124 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z618,(R (R (R Z4544 u39 39) u103 103) u124 124),Z618,Z618⟩,⟨(R Z1420 u32 32),(R Z5317 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2293 u124 124),Z6732,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3385,(R Z7280 u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4804 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1637 96),(R (R (R Z5455 u39 39) u91 91) u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u114 Z2600 114),Z6834,(R u114 Z2600 114),(R u114 Z2600 114)⟩,⟨Z3632,(R Z7430 u46 46),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7459,(R u65 Z20 65)⟩,⟨Z922,(R (R Z4847 u78 78) u102 102),Z922,Z922⟩,⟨(R u65 Z1698 65),(R Z5486 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R Z6870 u46 46),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z214 65),(R Z3914 u91 91),(R Z7639 u46 46),(R u65 Z214 65)⟩,⟨Z1099,(R Z5101 u91 91),Z1099,Z1099⟩,⟨(R u56 Z2046 56),(R (R Z5705 u102 102) u124 124),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z2917 57),Z7043,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z466,(R (R Z4323 u91 91) u102 102),(R Z7788 u47 47),Z466⟩,⟨Z1299,(R Z5220 u91 91),Z1299,Z1299⟩,⟨Z2213,(R Z5836 u124 124),Z2213,Z2213⟩,⟨(R Z3180 u64 64),(R Z7168 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),Z4624,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1499,(R Z5362 u102 102),Z1499,Z1499⟩,⟨Z2380,(R Z6760 u46 46),Z2380,Z2380⟩,⟨Z3491,Z7337,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3761,(R (R Z7483 u46 46) u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4873 u78 78) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,(R Z5531 u102 102),Z1789,Z1789⟩,⟨(R u53 Z2724 53),Z6907,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4046 u78 78),(R Z7663 u46 46),(R (R Z303 u15 15) u39 39)⟩,⟨Z1125,(R (R Z5139 u39 39) u103 103),Z1125,Z1125⟩,⟨(R u57 Z2100 57),(R (R Z5725 u39 39) u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2940 121),Z7070,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4380 u39 39) u103 103),(R (R Z7843 u46 46) u47 47),(R u79 Z532 79)⟩,⟨Z1329,(R (R (R Z5265 u39 39) u103 103) u124 124),Z1329,Z1329⟩,⟨Z2236,(R Z6336 u46 46),Z2236,Z2236⟩,⟨(R u128 Z3242 128),Z7200,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4757 u39 39) u78 78) u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1531,Z5390,Z1531,Z1531⟩,⟨Z2472,Z6783,Z2472,Z2472⟩,⟨Z3548,Z7383,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3828,(R Z7535 u46 46),(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),(R Z4903 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),Z5558,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),(R Z6942 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4180 u124 124),Z7699,(R u4 Z353 4)⟩,⟨Z1165,Z5163,Z1165,Z1165⟩,⟨(R Z2158 u46 46),(R Z5758 u124 124),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2982 121),Z7098,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4512 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1363,Z5291,Z1363,Z1363⟩,⟨Z2266,(R Z6657 u46 46),Z2266,Z2266⟩,⟨Z3341,Z7248,Z3341,Z3341⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4788 u39 39) u78 78) u103 103),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5428 u91 91) u124 124),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u128 Z2496 128),Z6813,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3594,Z7412,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3866,Z7588,(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),Z5079,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),(R (R (R Z5661 u39 39) u102 102) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6992,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4248,Z7748,(R u65 Z418 65)⟩,⟨(R u96 Z1213 96),(R Z5196 u102 102),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2179,Z5797,Z2179,Z2179⟩,⟨Z3066,Z7129,Z3066,Z3066⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4550 u39 39) u103 103),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1447,(R Z5325 u91 91),Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u47 47),Z6736,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3417,Z7294,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R (R (R Z5461 u39 39) u91 91) u103 103) u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z6842,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,⟨Z3642,Z7435,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,Z7466,(R u65 Z25 65)⟩,⟨Z935,(R (R (R Z4851 u39 39) u78 78) u103 103),Z935,Z935⟩,⟨Z1734,(R Z5493 u91 91),Z1734,Z1734⟩,⟨(R Z2665 u113 113),(R Z6879 u46 46),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z228,(R Z3993 u78 78),Z7644,Z228⟩,⟨Z1103,Z5107,Z1103,Z1103⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z5709 u39 39) u103 103),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u57 Z2922 57),Z7053,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4330 u91 91),Z7797,(R Z488 u78 78)⟩,⟨Z1305,(R Z5232 u124 124),Z1305,Z1305⟩,⟨Z2221,Z5852,Z2221,Z2221⟩,⟨(R u128 Z3196 128),Z7179,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u79 Z733 79),Z4672,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1507,(R (R Z5366 u39 39) u103 103),Z1507,Z1507⟩,⟨(R (R Z2399 u78 78) u102 102),Z6767,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3501,Z7344,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3786,Z7502,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R Z4878 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1805,(R (R Z5535 u39 39) u103 103),Z1805,Z1805⟩,⟨(R u53 Z2729 53),Z6921,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4130 u91 91),(R Z7674 u46 46),(R u79 Z321 79)⟩,⟨Z1129,(R (R (R Z5145 u39 39) u103 103) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R (R Z5731 u39 39) u103 103),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2946,Z7076,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z551 4),(R Z4410 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1336,Z5275,Z1336,Z1336⟩,⟨Z2240,(R Z6480 u46 46),Z2240,Z2240⟩,⟨(R u128 Z3247 128),Z7220,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4765 u78 78) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u96 Z1539 96),Z5398,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6788,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3566,(R Z7388 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3832,(R Z7554 u47 47),(R u4 Z156 4)⟩,⟨Z1023,Z5064,Z1023,Z1023⟩,⟨(R u68 Z1848 68),Z5565,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,Z6960,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),Z4190,(R Z7708 u46 46),(R u68 Z367 68)⟩,⟨Z1177,(R Z5169 u124 124),Z1177,Z1177⟩,⟨Z2163,Z5766,Z2163,Z2163⟩,⟨(R u57 Z3002 57),Z7109,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4518 u39 39) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1396,Z5305,Z1396,Z1396⟩,⟨Z2270,Z6718,Z2270,Z2270⟩,⟨Z3355,(R Z7254 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R Z784 u32 32),(R Z4792 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5445 u91 91) u102 102),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u128 Z2500 128),Z6821,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3603,Z7418,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3875,(R Z7594 u47 47),(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),Z5086,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),(R Z5673 u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),(R Z6998 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4268 u102 102),Z7757,(R u65 Z427 65)⟩,⟨(R Z1231 u120 120),(R Z5205 u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2183,Z5809,Z2183,Z2183⟩,⟨(R Z3075 u64 64),(R Z7134 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z645,Z4563,Z645,Z645⟩,⟨Z1471,Z5332,Z1471,Z1471⟩,⟨Z2323,Z6740,Z2323,Z2323⟩,⟨Z3424,Z7298,Z3424,Z3424⟩⟩,⟨⟨(R Z887 u50 50),(R (R (R Z4815 u39 39) u78 78) u103 103),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5466 u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2613,Z6846,Z2613,Z2613⟩,⟨Z3649,Z7442,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34783 ok34783)
