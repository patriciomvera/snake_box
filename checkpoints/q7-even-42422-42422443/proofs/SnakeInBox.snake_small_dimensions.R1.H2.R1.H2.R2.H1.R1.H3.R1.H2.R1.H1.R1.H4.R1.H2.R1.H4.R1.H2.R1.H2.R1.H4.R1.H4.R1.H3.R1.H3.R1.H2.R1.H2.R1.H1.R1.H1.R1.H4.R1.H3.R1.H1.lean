import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s37333 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227927) (lf 8560136009401529499670) (lf 90117)) (node (lf 12819095695) (lf 117656804573268) (lf 12819095695) (lf 12819095695)) (node (lf 8338874188302428700867) (lf 126456320278586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1022435873407041568) (lf 1892579) (lf 1892579))) (node (node (lf 1253521) (lf 3408207) (lf 7674728330355460833316) (lf 1253521)) (node (lf 1400875) (lf 10603888684) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 15301640276) (lf 13893197963) (lf 13893197963)) (node (lf 614443) (lf 140749300523056) (lf 614443) (lf 614443))) (node (node (lf 1543675923) (lf 3391869) (lf 1153025970828460092) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 1135006070465789996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 882782499422896140) (lf 14027432137) (lf 14027432137)) (node (lf 141303419117745) (lf 1044953867785887832) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14564139161) (lf 1035926879402246196) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 1080962874132299828) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 1044916484390543380) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056379) (lf 1153042460416114702) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597573) (lf 3326245) (lf 7969822186842263846938) (lf 1597573)) (node (lf 12013887651) (lf 981902375571374166) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1135019264605585484) (lf 1630279) (lf 1630279)) (node (lf 8707908163813707907236) (lf 936838889090973732) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476770955) (lf 3277145) (lf 8117423167627042734118) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 837769596852715574) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939107644646129676) (lf 131955757547606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389533805) (lf 140752723574840) (lf 8389533805) (lf 8389533805))) (node (node (lf 83418980840614172431630340) (lf 98966650789940) (lf 8560226106682844512324) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 113255335444524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 693632414584619022) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 7674566187574735667212) (lf 811059) (lf 811059))) (node (node (lf 120409073901723) (lf 1080963975053443126) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860077) (lf 837769591886659638) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853197) (lf 1130506870629826582) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529086) (lf 6936768486617095995412) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1155205) (lf 3473719) (lf 6936804522011184791584) (lf 1155205)) (node (lf 3691323431) (lf 1035953267681312868) (lf 3691323431) (lf 3691323431)) (node (lf 1646665) (lf 131955086458956) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 1022421580158320678) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13758505101) (lf 3506533) (lf 8117423173124600873008) (lf 13758505101)) (node (lf 925745) (lf 1135019266887614540) (lf 925745) (lf 925745)) (node (lf 1695823) (lf 138553766936676) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 140752723607612) (lf 7584211047) (lf 7584211047))) (node (node (lf 118207768879251) (lf 139648581034110) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669463) (lf 15301640236) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384979) (lf 936826794463068174) (lf 14564384979) (lf 14564384979)) (node (lf 9224480056518695862450) (lf 1153049057351761932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832378005) (lf 12482723847) (lf 14832378005) (lf 14832378005)) (node (lf 1040447) (lf 119858981978166) (lf 1040447) (lf 1040447)) (node (lf 14698602655) (lf 792718203456716826) (lf 14698602655) (lf 14698602655)) (node (lf 3260675) (lf 7674701299961603538964) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204805) (lf 3547567) (lf 6789149506826970382372) (lf 204805)) (node (lf 3825541157) (lf 1135039056419192944) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 125358150811726) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388489) (lf 1130506872374657072) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473613) (lf 3539307) (lf 7969849224932702535736) (lf 3288473613)) (node (lf 12550840499) (lf 1135026963469008986) (lf 12550840499) (lf 12550840499)) (node (lf 16040714439) (lf 675616916563476492) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913489) (lf 140752723673156) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972893719) (lf 131950455947308) (lf 5972893719) (lf 5972893719)) (node (lf 3825639465) (lf 9297996781644673400884) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 747678908648046612) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 8117315068041846112270) (lf 7986798679) (lf 7986798679))) (node (node (lf 105014166282395) (lf 1135019265209892940) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228259873) (lf 8043708259921224646714) (lf 4228259873) (lf 4228259873)) (node (lf 14832836817) (lf 1022407286104293408) (lf 14832836817) (lf 14832836817)) (node (lf 3244301) (lf 6789140491931134230550) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3244315) (lf 1153025968278323222) (lf 155655)) (node (lf 10805829777) (lf 119855827861588) (lf 10805829777) (lf 10805829777)) (node (lf 55531042086981) (lf 139650460008506) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 140748226584608) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646745) (lf 3244369) (lf 6789194543922755797030) (lf 1646745)) (node (lf 12550758563) (lf 131951999451180) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1135039055815114836) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 1022421581366280248) (lf 1941707) (lf 1941707))) (node (node (lf 10403094675) (lf 3506557) (lf 1153035866433257532) (lf 10403094675)) (node (lf 103916265447589) (lf 12214255660) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579089) (lf 1022431474018287628) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818464107209818288) (lf 140752723869788) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1270064574753816586) (lf 12080701492) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015911211163) (lf 117659824472116) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224362949183415074970) (lf 693636812631130134) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020088513050675216444) (lf 6936651393026784149524) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1597575) (lf 3326247) (lf 1153024869035114522) (lf 1597575)) (node (lf 55528894341157) (lf 1080981567239487574) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 8855401037858544992332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 1022435873675477028) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3391835) (lf 6936804530807277813808) (lf 13624270987)) (node (lf 3288653839) (lf 1144014371514466358) (lf 3288653839) (lf 3288653839)) (node (lf 121510062301381) (lf 125358956118106) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 1022424880169648188) (lf 7315693645) (lf 7315693645))) (node (node (lf 12147957909) (lf 10604306516) (lf 1153042464039993412) (lf 12147957909)) (node (lf 34638441930791) (lf 13825065004) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133264076869) (lf 747675610113163278) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056437) (lf 6936768482219049484300) (lf 2056437) (lf 2056437))) (node (node (lf 10805797013) (lf 1144014369970962486) (lf 10805797013) (lf 10805797013)) (node (lf 68723570810925) (lf 9371783759039157452854) (lf 68723570810925) (lf 68723570810925)) (node (lf 2072797) (lf 1022425977131155478) (lf 2072797) (lf 2072797)) (node (lf 17249067199) (lf 7010591491709087449108) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1105927) (lf 3309881) (lf 8117396142730743578656) (lf 1105927)) (node (lf 127005875298467) (lf 15301927012) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028807) (lf 139651667968076) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 936839988602601510) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9961593089371192508422) (lf 3457383) (lf 1153030368069730352) (lf 9961593089371192508422)) (node (lf 11879645328) (lf 1135020366399242318) (lf 11879645328) (lf 11879645328)) (node (lf 100949364581849158054887438) (lf 139653412798566) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 936853182742134846) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615985488019) (lf 102263507337260) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 1144040757645852716) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577667287) (lf 1022438071222370318) (lf 16577667287) (lf 16577667287)) (node (lf 8389566517) (lf 1153002877996924942) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684796045) (lf 927853682484691020) (lf 12684796045) (lf 12684796045)) (node (lf 105015911309471) (lf 9371972910223507357750) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114456223) (lf 1022420479841370138) (lf 17114456223) (lf 17114456223)) (node (lf 3482023) (lf 1153030366190682132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 335897) (lf 3260741) (lf 7010555471708161441828) (lf 335897)) (node (lf 7046897705) (lf 16912523388) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 131955220676686) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 1022424879364341808) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436219409) (lf 3457393) (lf 8560172056890246201400) (lf 5436219409)) (node (lf 12282388643) (lf 15436333158) (lf 12282388643) (lf 12282388643)) (node (lf 62127843434573) (lf 720652912837263372) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 990900776317190214) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825475609) (lf 1105964) (lf 3825475609) (lf 3825475609)) (node (lf 101717107974297) (lf 8043699249423435006004) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691760790363645214744) (lf 1022418280415428628) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783959) (lf 8117360104038119899150) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014166282383) (lf 1144026463994478599) (lf 105014166282383) (lf 105014166282383)) (node (lf 3825606689) (lf 1080966172667183162) (lf 3825606689) (lf 3825606689)) (node (lf 14832771233) (lf 1022413883174158368) (lf 14832771233) (lf 14832771233)) (node (lf 3162383) (lf 6936768487716607623190) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286731) (lf 3277089) (lf 1153035863883120662) (lf 286731)) (node (lf 1335331) (lf 1089620) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 9298086866831360507980) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076771388835266596) (lf 792723701014855716) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1006739467) (lf 3473749) (lf 1153018272770555942) (lf 1006739467)) (node (lf 33538393350181) (lf 837768497341087796) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458688525) (lf 1144052852273938516) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958059) (lf 936849884207251512) (lf 1958059) (lf 1958059))) (node (node (lf 12013723795) (lf 3408255) (lf 1153029269497610302) (lf 12013723795)) (node (lf 134702591025317) (lf 12482723884) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 1044912086344032268) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 6493893502061884063756) (lf 958563) (lf 958563))) (node (node (lf 14698143899) (lf 1144013269854748679) (lf 14698143899) (lf 14698143899)) (node (lf 9224218816401005428890) (lf 9371972909123995729972) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718605901) (lf 738672808904917014) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224522429) (lf 7010483405318030360596) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335443) (lf 3457325) (lf 7010501426313609642016) (lf 1335443)) (node (lf 99517145063587) (lf 1026940570734198874) (lf 99517145063587) (lf 99517145063587)) (node (lf 127007486173379) (lf 8855419052257054507084) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 140748495020068) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3539291) (lf 7010609521500759752752) (lf 1155085)) (node (lf 11142328850567661961254) (lf 1135009371282964538) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 121509793800333) (lf 9372026973210245202010) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 1022431477239513148) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832446984211) (lf 125354929872996) (lf 1153049061244076102) (lf 47832446984211)) (node (lf 34638307581975) (lf 138546787287084) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995510293) (lf 828740403405979662) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023651) (lf 8117360102938608271372) (lf 2023651) (lf 2023651))) (node (node (lf 10403094669) (lf 102263507550266) (lf 10403094669) (lf 10403094669)) (node (lf 16980091061) (lf 113261912113206) (lf 16980091061) (lf 16980091061)) (node (lf 2089179) (lf 1022438071759241238) (lf 2089179) (lf 2089179)) (node (lf 141304359002353) (lf 8117396136133673811988) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 581639) (lf 3440955) (lf 1153024869437767712) (lf 581639)) (node (lf 1035927981128999046) (lf 1144039658738401380) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5973352521) (lf 13825114190) (lf 5973352521) (lf 5973352521)) (node (lf 108807456308923179341512744) (lf 1044926379995193382) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 927828394321764486) (lf 3228009) (lf 1153042462697816112) (lf 927828394321764486)) (node (lf 131953274978448) (lf 131951999451220) (lf 131953274978448) (lf 131953274978448)) (node (lf 114912858300559) (lf 9372081028500401651824) (lf 114912858300559) (lf 114912858300559)) (node (lf 1040495) (lf 1022431477776384068) (lf 1040495) (lf 1040495))) (node (node (lf 7895918115861830975622) (lf 113258623778860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 16912449580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 675621314609987604) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 1153006176531857422) (lf 16980549861) (lf 16980549861))) (node (node (lf 846764701211852940) (lf 112159246417996) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015844192414) (lf 139650191573046) (lf 105015844192414) (lf 105015844192414)) (node (lf 2105565) (lf 972862188551864346) (lf 2105565) (lf 2105565)) (node (lf 3178761) (lf 1153049057888632852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187975) (lf 3211591) (lf 8560081973902582349860) (lf 1187975)) (node (lf 15637749927) (lf 17046741118) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 1080981565829988436) (lf 6107537483) (lf 6107537483)) (node (lf 909421) (lf 972874283179769904) (lf 909421) (lf 909421))) (node (node (lf 14026940559) (lf 3424627) (lf 1153035866164822072) (lf 14026940559)) (node (lf 1482805) (lf 1144052854421438588) (lf 1482805) (lf 1482805)) (node (lf 12396716465226540187664) (lf 747674510601535500) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507191877809) (lf 140750776721478) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780631) (lf 837768495663366196) (lf 10805780631) (lf 10805780631)) (node (lf 833265998702641304) (lf 9371864822732938641460) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384921) (lf 1022424877485293588) (lf 14564384921) (lf 14564384921)) (node (lf 16577650871) (lf 8117414147233648443406) (lf 16577650871) (lf 16577650871))) (node (node (lf 105014032031895) (lf 1035941173053407310) (lf 105014032031895) (lf 105014032031895)) (node (lf 1597507) (lf 8043744288718243676218) (lf 1597507) (lf 1597507)) (node (lf 17248755873) (lf 1022420480244023328) (lf 17248755873) (lf 17248755873)) (node (lf 3178773) (lf 7969822184643240591382) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 6936768489915630878746) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 139646433132549) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1026932871938080844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 846766896543399972) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812062219) (lf 3473751) (lf 8560118003799113007142) (lf 1812062219)) (node (lf 59926403915789) (lf 1080962877219536948) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132727140365) (lf 9371927891819419615318) (lf 51132727140365) (lf 51132727140365)) (node (lf 1663147) (lf 1022438074040942648) (lf 1663147) (lf 1663147))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 1153042463637340222) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 981896874993221676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107586579) (lf 666610816820346894) (lf 6107586579) (lf 6107586579)) (node (lf 974947) (lf 7674512144379207122956) (lf 974947) (lf 974947))) (node (node (lf 14698111115) (lf 963870384741597238) (lf 14698111115) (lf 14698111115)) (node (lf 4094124077) (lf 9372026952319524274228) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 1022413882503069718) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 6789140490831622602772) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 106501) (lf 3375413) (lf 6936768493214165762080) (lf 106501)) (node (lf 8412526037914533249156) (lf 14630838362) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 8855464088253328293964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 828753597545512998) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887797121270128132100) (lf 3375461) (lf 7969840213335401267248) (lf 9887797121270128132100)) (node (lf 401453) (lf 981896879556739148) (lf 401453) (lf 401453)) (node (lf 8707800064226900869260) (lf 126459138850916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 1022438074309378108) (lf 16980484325) (lf 16980484325))) (node (node (lf 10256777044238889312262) (lf 1294471) (lf 1153042465382170712) (lf 10256777044238889312262)) (node (lf 105015777091735) (lf 1080983764853276716) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 1022421578547707918) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 1153025967607234572) (lf 2056371) (lf 2056371))) (node (node (lf 14832328845) (lf 1026922978548154426) (lf 14832328845) (lf 14832328845)) (node (lf 516155) (lf 1144014369366638646) (lf 516155) (lf 516155)) (node (lf 1761439) (lf 1022405086678351898) (lf 1761439) (lf 1761439)) (node (lf 141304291885296) (lf 7674692292762348781588) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1630343) (lf 3350935) (lf 1153035864554209312) (lf 1630343)) (node (lf 3288670247) (lf 1135033558861054054) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 117661569302606) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404901) (lf 1022418282294476848) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2214731791) (lf 3359083) (lf 8117414170323392626744) (lf 2214731791)) (node (lf 3959857203) (lf 1080981568917209174) (lf 3959857203) (lf 3959857203)) (node (lf 14027448463) (lf 639588119544446988) (lf 14027448463) (lf 14027448463)) (node (lf 16175194319) (lf 1022438074846249028) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253401) (lf 119855693643820) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 7527109350565335220276) (lf 3825655861) (lf 3825655861)) (node (lf 16577650887) (lf 720657310883774484) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 1153009475066789902) (lf 2023543) (lf 2023543))) (node (node (lf 990895282450497676) (lf 981896878013235276) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 139650796011678) (lf 8043699252721969889338) (lf 139650796011678) (lf 139650796011678)) (node (lf 1777825) (lf 1044959918455324698) (lf 1777825) (lf 1777825)) (node (lf 3293449) (lf 6789122477532624715798) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187973) (lf 3342663) (lf 8560118002699601379364) (lf 1187973)) (node (lf 12416589993) (lf 98966650126380) (lf 12416589993) (lf 12416589993)) (node (lf 14698520779) (lf 1080983764853276756) (lf 14698520779) (lf 14698520779)) (node (lf 909411) (lf 1044931877553332272) (lf 909411) (lf 909411))) (node (node (lf 11879587985) (lf 3449251) (lf 8560280143281303289912) (lf 11879587985)) (node (lf 33538930286613) (lf 927840484519739436) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595529) (lf 828739303894351884) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057660081) (lf 1022438075651555408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393365) (lf 963869285229969460) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 9371873829932193398836) (lf 34638710399003) (lf 34638710399003)) (node (lf 51133398212635) (lf 1022431474555158548) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007675) (lf 1153029266276384782) (lf 1007675) (lf 1007675))) (node (node (lf 12819095707) (lf 13825531982) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 119859250413626) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 891800693793931296) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 7305757412386998288406) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 1153024868766679062) (lf 155653)) (node (lf 7010483411371519295630) (lf 119852807913477) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 131953878499386) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1022438072430329888) (lf 1859779) (lf 1859779))) (node (node (lf 1384593) (lf 3457359) (lf 1153030367264423972) (lf 1384593)) (node (lf 368683) (lf 117658348077100) (lf 368683) (lf 368683)) (node (lf 14698504387) (lf 1144039658134208596) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 140754334122032) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812111379) (lf 3416479) (lf 1153029269363392572) (lf 1812111379)) (node (lf 101716973740197) (lf 1144013269854748716) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579145) (lf 1022424876948422668) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464107210014928) (lf 1044959922616074328) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7969822190145161576596) (lf 12080021509) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559979) (lf 12080283700) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832853203) (lf 1044959918052671508) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 1153049057485979662) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1138823) (lf 3162407) (lf 8117396139432208695322) (lf 1138823)) (node (lf 8338730055520019054755) (lf 1026938371710943318) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 1144026463994544204) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 1022431475628900388) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624254603) (lf 3293529) (lf 1153025969352065062) (lf 13624254603)) (node (lf 3288686631) (lf 918834390145531958) (lf 3288686631) (lf 3288686631)) (node (lf 114912724082885) (lf 9298239994716249522262) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194637) (lf 855787289937690684) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182981059645284720644) (lf 100066162434102) (lf 1153035866970128452) (lf 10182981059645284720644)) (node (lf 9002857885867424645268) (lf 981897974504865836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 981902380672499858) (lf 720654012348891150) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 679987) (lf 1153009474932572172) (lf 679987) (lf 679987))) (node (node (lf 120409073868947) (lf 12214902838) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094074925) (lf 8043618185729653817398) (lf 4094074925) (lf 4094074925)) (node (lf 16980353243) (lf 882787996981035030) (lf 16980353243) (lf 16980353243)) (node (lf 1720444884832141374) (lf 7231916391796985692180) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1220741) (lf 3522871) (lf 7010591498306157215776) (lf 1220741)) (node (lf 6912663591) (lf 1080989263820882020) (lf 6912663591) (lf 6912663591)) (node (lf 4899528773) (lf 9298239989218691383372) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 882796793074057254) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 918813498284261508) (lf 3539301) (lf 1153025970023153712) (lf 918813498284261508)) (node (lf 62125695672361) (lf 1144026466142371916) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523139599) (lf 139653278580836) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523751535) (lf 140750105829436) (lf 8523751535) (lf 8523751535))) (node (node (lf 100615985504407) (lf 98964972404780) (lf 100615985504407) (lf 100615985504407)) (node (lf 100617327796375) (lf 1144039658134208556) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 1022431474152505358) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 6789068429939049660430) (lf 2007157) (lf 2007157))) (node (node (lf 12684894349) (lf 12483354682) (lf 12684894349) (lf 12684894349)) (node (lf 69823216705591) (lf 9298140897932261146678) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114554575) (lf 828747000475746330) (lf 17114554575) (lf 17114554575)) (node (lf 3293443) (lf 1153025968144105492) (lf 3293443) (lf 3293443)))) (node (node (node (lf 204817) (lf 3178821) (lf 7674593222366639472676) (lf 204817)) (node (lf 7046766629) (lf 1135039056553410672) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 9298185947122674466894) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388457) (lf 855780692867924016) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435957261) (lf 3285391) (lf 8117423177522647384120) (lf 5435957261)) (node (lf 12148170915) (lf 1144034162723766362) (lf 12148170915) (lf 12148170915)) (node (lf 13893165199) (lf 1022399588180606988) (lf 13893165199) (lf 13893165199)) (node (lf 62129454063665) (lf 1022431477910601798) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797333) (lf 360453) (lf 2214797333) (lf 2214797333)) (node (lf 3825639449) (lf 9371783757939645825076) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 792714904921833492) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 1153012773601722382) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521357582479) (lf 1135019265344110668) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094107697) (lf 8412643141396086767674) (lf 4094107697) (lf 4094107697)) (node (lf 17248788697) (lf 747685505717813280) (lf 17248788697) (lf 17248788697)) (node (lf 3260685) (lf 6936714444521079078934) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286727) (lf 3178785) (lf 8560172038198548529174) (lf 286727)) (node (lf 1319071) (lf 125353251864660) (lf 1319071) (lf 1319071)) (node (lf 97926090784102505085681668) (lf 9372080998813587701818) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 64328745918533) (lf 140752723378208) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1646761) (lf 3260753) (lf 6936768496512700645414) (lf 1646761)) (node (lf 12550758539) (lf 1294380) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921925) (lf 1144046255204073556) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941675) (lf 882806688678707256) (lf 1941675) (lf 1941675))) (node (node (lf 12013707411) (lf 3539325) (lf 1153040264479834172) (lf 12013707411)) (node (lf 103916265447573) (lf 1135007169977434156) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174948553) (lf 972854491970469900) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464106941382832) (lf 140754334482524) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10671579283) (lf 1135006071204577332) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029098) (lf 119858847760436) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 1022401787874983958) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 7969669061156398088212) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1204363) (lf 3375405) (lf 1153025968546758682) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 14362001413) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768226848774) (lf 117661435084876) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 1022438072698765348) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 3440987) (lf 7674674293757002055728) (lf 11476885643)) (node (lf 4228259855) (lf 102265185271866) (lf 4228259855) (lf 4228259855)) (node (lf 130306155323589) (lf 126458467762266) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 891816086956720188) (lf 7315693613) (lf 7315693613))) (node (node (lf 810731505810817156) (lf 117658348478550) (lf 8560226107782356140102) (lf 810731505810817156)) (node (lf 34638441930775) (lf 119852807913516) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133264076821) (lf 1022408384407977998) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007267) (lf 7010555458514021908492) (lf 2007267) (lf 2007267))) (node (node (lf 10805797005) (lf 918836587491065914) (lf 10805797005) (lf 10805797005)) (node (lf 12685107381) (lf 8043699250522946633782) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 1022431474689376278) (lf 16980353229) (lf 16980353229)) (node (lf 17114783935) (lf 7231952420594004721684) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 122887) (lf 3326265) (lf 8560118000500578123808) (lf 122887)) (node (lf 819747502366670982) (lf 1135032459349426276) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5436416069) (lf 9372081008709192351820) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 1022431475763118118) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 711647915559436422) (lf 3539303) (lf 1153035865627951152) (lf 711647915559436422)) (node (lf 16107577512) (lf 1144027565653999694) (lf 16107577512) (lf 16107577512)) (node (lf 12322920481182758551566) (lf 9372081023002843512934) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927759) (lf 1022431477373730878) (lf 7449927759) (lf 7449927759))) (node (node (lf 118209782145171) (lf 102263641554988) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 16107044908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384919) (lf 1044959917650018318) (lf 14564384919) (lf 14564384919)) (node (lf 7852564565) (lf 6936651389728249266190) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832279693) (lf 112155823800325) (lf 14832279693) (lf 14832279693)) (node (lf 140200551866551) (lf 126456051843126) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144034166482518174) (lf 882790196004290586) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3514795) (lf 1153035863748902932) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598041) (lf 3293509) (lf 7231916400593078714404) (lf 598041)) (node (lf 11342766245) (lf 16912449543) (lf 11342766245) (lf 11342766245)) (node (lf 8560262142083443769540) (lf 138552290541646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 891809489886953520) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956877) (lf 3482023) (lf 1153029269094957112) (lf 9731956877)) (node (lf 12282388627) (lf 16107421808) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 1022405085738827788) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 1022438074980466758) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972959257) (lf 138547525812268) (lf 5972959257) (lf 5972959257)) (node (lf 833265998702641304) (lf 8412634130898297126964) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691760790363645214744) (lf 846758100450377748) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783927) (lf 1153018271159943182) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805829775) (lf 113258623828046) (lf 10805829775) (lf 10805829775)) (node (lf 1441185969646010416) (lf 12482936890) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 17248788641) (lf 828750299010629664) (lf 17248788641) (lf 17248788641)) (node (lf 3211535) (lf 1153018271696814102) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548875) (lf 3293473) (lf 1153042460952985622) (lf 548875)) (node (lf 2617548835) (lf 688135) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 9371873843126332932172) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 1022413883442593828) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1812045835) (lf 3490133) (lf 6936804525309719674918) (lf 1812045835)) (node (lf 26941055082509) (lf 918833290633904180) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140421) (lf 8855419057754612645974) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 1022431476971077688) (lf 1859787) (lf 1859787))) (node (node (lf 14161207443) (lf 3441023) (lf 1153030369009254462) (lf 14161207443)) (node (lf 134702591025301) (lf 1135009369000722476) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 1044959917515800588) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 7674485122781442850828) (lf 958547) (lf 958547))) (node (node (lf 12550627475) (lf 837769595174993974) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 126455917625396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556749) (lf 1022407285433204758) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445872513900345131228) (lf 7969714097152671875092) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3522861) (lf 1153011675298037792) (lf 1597587)) (node (lf 125906229436579) (lf 1080983766262743130) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 119860458373196) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 140752723410980) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9887652990688889487364) (lf 3195229) (lf 7231970450385677025328) (lf 9887652990688889487364)) (node (lf 11142328850567661961230) (lf 1144016570537721914) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 130305886822541) (lf 138553095848026) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177957) (lf 972880880249536572) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256632912558071889926) (lf 1294341) (lf 1153040265822011472) (lf 10256632912558071889926)) (node (lf 93696104730989123407855654) (lf 139646433132588) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 1022418280012775438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 1153018271025725452) (lf 2023635) (lf 2023635))) (node (node (lf 12684845205) (lf 963872583764852794) (lf 12684845205) (lf 12684845205)) (node (lf 138551150198964) (lf 981884780365381686) (lf 138551150198964) (lf 138551150198964)) (node (lf 1794207) (lf 1044917583902171158) (lf 1794207) (lf 1794207)) (node (lf 17249067261) (lf 8560117993903508357140) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1171591) (lf 3473723) (lf 1153025968949411872) (lf 1171591)) (node (lf 1035927981061849222) (lf 15435874309) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047094345) (lf 1135020364117213262) (lf 7047094345) (lf 7047094345)) (node (lf 13282128667113555558440) (lf 1044959919260631078) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 927828394254614662) (lf 3260777) (lf 1153049059767681072) (lf 927828394254614662)) (node (lf 131953274978448) (lf 1294420) (lf 131953274978448) (lf 131953274978448)) (node (lf 14027448519) (lf 139654889193596) (lf 14027448519) (lf 14027448519)) (node (lf 909391) (lf 972885278296047684) (lf 909391) (lf 909391))) (node (node (lf 7896026202252887867526) (lf 8926167084) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 17046683692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134471) (lf 1022399588717477908) (lf 14430134471) (lf 14430134471)) (node (lf 16980549813) (lf 6493974567954688507918) (lf 16980549813) (lf 16980549813))) (node (node (lf 990879889287708812) (lf 963882476215304199) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 139650796044470) (lf 9372080996614564446262) (lf 139650796044470) (lf 139650796044470)) (node (lf 1810593) (lf 1022435873004388378) (lf 1810593) (lf 1810593)) (node (lf 3211529) (lf 6789095455934860443670) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253511) (lf 3227975) (lf 1153018272636338212) (lf 1253511)) (node (lf 11879653541) (lf 17046683655) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 14362001492) (lf 6107553867) (lf 6107553867)) (node (lf 893027) (lf 1022435874480783408) (lf 893027) (lf 893027))) (node (node (lf 10805715085) (lf 3473779) (lf 8117540271112959230008) (lf 10805715085)) (node (lf 31339638579237) (lf 819754091852234796) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716465226405969936) (lf 1022408384273760268) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057856721) (lf 140752723689542) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393367) (lf 918833288956182580) (lf 12416393367) (lf 12416393367)) (node (lf 101717040758936) (lf 8486430114392524308532) (lf 101717040758936) (lf 101717040758936)) (node (lf 119311374549144) (lf 891794096724164628) (lf 119311374549144) (lf 119311374549144)) (node (lf 1024123) (lf 1153024868229808142) (lf 1024123) (lf 1024123))) (node (node (lf 10671579287) (lf 1080977169192976462) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 8855401027962940342330) (lf 4765294659) (lf 4765294659)) (node (lf 17248690337) (lf 1022421579755667488) (lf 17248690337) (lf 17248690337)) (node (lf 3195157) (lf 8560117995003019984918) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1153018271965249562) (lf 1138821)) (node (lf 12013838499) (lf 139646903238740) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 1035940071327039564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705543946405) (lf 1022420480512458788) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 2885804043) (lf 3178841) (lf 1153022670817132582) (lf 2885804043)) (node (lf 90671650296583557193433100) (lf 12080889908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132458639373) (lf 8486529212276024311894) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023323630321834) (lf 1044936275599843384) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1220629) (lf 1089543) (lf 7674737355146901635140) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1080976068271767596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 1022398488803180558) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 6936651388628737638412) (lf 974931) (lf 974931))) (node (node (lf 14698373275) (lf 963870384875814966) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 138550545711156) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 828744801452490774) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 7231862348601457147924) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 172037) (lf 3424565) (lf 7674638256163890004000) (lf 172037)) (node (lf 1026919682161262724) (lf 1135026961925505114) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 125358016593996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 1022418281623388198) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797121270329483268) (lf 3391845) (lf 8117414165925346115632) (lf 9887797121270329483268)) (node (lf 7583703085) (lf 1026932875830526028) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132620) (lf 9371981942711529554020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 1044938474623098940) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777044238822162438) (lf 138549069389948) (lf 1153049062720471132) (lf 10256777044238822162438)) (node (lf 135802505339063) (lf 14630469676) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104419557713788998) (lf 882783598934523918) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1859795) (lf 1153029266142167052) (lf 1859795) (lf 1859795))) (node (node (lf 14832607387) (lf 1080966174076698682) (lf 14832607387) (lf 14832607387)) (node (lf 8523341883) (lf 8043744286519220420662) (lf 8523341883) (lf 8523341883)) (node (lf 2089167) (lf 738675007928172570) (lf 2089167) (lf 2089167)) (node (lf 3162371) (lf 7969840197942238478356) (lf 3162371) (lf 3162371)))) (node (node (node (lf 139271) (lf 3375425) (lf 1153040262600785952) (lf 139271)) (node (lf 3825541159) (lf 1135033558995271782) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 119860592590926) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659625) (lf 846773493613166640) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288473615) (lf 3391851) (lf 8560136028093227171896) (lf 3288473615)) (node (lf 3959873587) (lf 14362591318) (lf 3959873587) (lf 3959873587)) (node (lf 131405666967695) (lf 1022395190134030348) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718439) (lf 1044942872669610052) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 119855827861548) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813353) (lf 7600896326860307644468) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430036119) (lf 1022405086275698708) (lf 14430036119) (lf 14430036119)) (node (lf 8523800679) (lf 7674584203072756809742) (lf 8523800679) (lf 8523800679))) (node (node (lf 990895282853150860) (lf 13691297868) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228358177) (lf 112162668904506) (lf 4228358177) (lf 4228358177)) (node (lf 2105553) (lf 140747823931418) (lf 2105553) (lf 2105553)) (node (lf 3326217) (lf 6936696430122569564182) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253509) (lf 3375437) (lf 1153024869706203172) (lf 1253509)) (node (lf 15637815465) (lf 100066161770540) (lf 15637815465) (lf 15637815465)) (node (lf 13758980235) (lf 14630469716) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 1044959919931719728) (lf 909387) (lf 909387))) (node (node (lf 14027071633) (lf 3187075) (lf 1153042463234687032) (lf 14027071633)) (node (lf 31339638464533) (lf 98961684070444) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948559) (lf 1022418279878557708) (lf 16174948559) (lf 16174948559)) (node (lf 141303419314385) (lf 1044959922079203408) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14563877013) (lf 963869285364187188) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 963869282075836468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388745191374922) (lf 972858890016981012) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2072827) (lf 1153030365788028942) (lf 2072827) (lf 2072827))) (node (node (lf 105014031999119) (lf 1135020364855738446) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624729795) (lf 9298140900131284402234) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 1022425977802244128) (lf 811075) (lf 811075)) (node (lf 3326229) (lf 7674692293861860409366) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 548869) (lf 3326231) (lf 7305766419586253045782) (lf 548869)) (node (lf 1318945) (lf 119855693643860) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 9372026955618059157562) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 1044923081460310048) (lf 1859747) (lf 1859747))) (node (node (lf 1646737) (lf 3178833) (lf 1153035864822644772) (lf 1646737)) (node (lf 3959791659) (lf 119857371365420) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 15435874388) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 846777891659677752) (lf 1958125) (lf 1958125))) (node (node (lf 1812127763) (lf 3441021) (lf 1153030368875036732) (lf 1812127763)) (node (lf 101716973740181) (lf 100061195714604) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948557) (lf 891789698677653516) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014896) (lf 140752723837016) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1269787) (lf 12080685108) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 1135006070466052148) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698569883) (lf 140747421278228) (lf 14698569883) (lf 14698569883)) (node (lf 14020088513050675347548) (lf 5903633724897170210836) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1204359) (lf 3211559) (lf 1153022670011826202) (lf 1204359)) (node (lf 1351717) (lf 1026938371845161046) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 8043744298613848326220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 936838890701586468) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403045515) (lf 3342681) (lf 1153030367398641702) (lf 10403045515)) (node (lf 3288686607) (lf 100066162016310) (lf 3288686607) (lf 3288686607)) (node (lf 114912724082829) (lf 138552827412566) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 1022421581634715708) (lf 7584194605) (lf 7584194605))) (node (node (lf 10268876947) (lf 112160790339660) (lf 8560262135479863541828) (lf 10268876947)) (node (lf 1499191) (lf 1026933971449659436) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 1022405085873045518) (lf 48933972369429) (lf 48933972369429)) (node (lf 111830139851395718072385586) (lf 7674584201973245181964) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073868939) (lf 12214919222) (lf 120409073868939) (lf 120409073868939)) (node (lf 8389107765) (lf 102266795671606) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1022424877619511318) (lf 16980353229) (lf 16980353229)) (node (lf 1720444884832075838) (lf 7674638249566820237332) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1351813) (lf 3227961) (lf 7674674284960909033504) (lf 1351813)) (node (lf 88859811120682653817520134) (lf 15301910628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 9372026965513663807564) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1022424878693253158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171471) (lf 3408231) (lf 8117450194722365145136) (lf 1171471)) (node (lf 7583703085) (lf 113260301549646) (lf 7583703085) (lf 7583703085)) (node (lf 44535523106831) (lf 9372081021903331885156) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 140754334220348) (lf 7584211023) (lf 7584211023))) (node (node (lf 118208171548823) (lf 98965106622508) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 1080990361923141676) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 1022435872199081998) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 6936642382528994508814) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832377997) (lf 1135009369739460666) (lf 14832377997) (lf 14832377997)) (node (lf 8523341883) (lf 9371927874227233570870) (lf 8523341883) (lf 8523341883)) (node (lf 14430101663) (lf 1022418280818081818) (lf 14430101663) (lf 14430101663)) (node (lf 3416479) (lf 7674728321559367811092) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335889) (lf 3195205) (lf 6789194542823244169252) (lf 335889)) (node (lf 3825606697) (lf 1144046255673950320) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 126457662455886) (lf 14564335817) (lf 14564335817)) (node (lf 1080992019110461640) (lf 1022421580829409328) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288604689) (lf 3375473) (lf 8560145035292481929272) (lf 3288604689)) (node (lf 12148170899) (lf 15302115428) (lf 12148170899) (lf 12148170899)) (node (lf 8781587041621250719886) (lf 693631315072991244) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992464) (lf 972886377807675462) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 1089580) (lf 3825410069) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 7600977391653600460852) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106603593) (lf 1022413882368851988) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 6936768483318561112078) (lf 7986667575) (lf 7986667575))) (node (node (lf 105014166282391) (lf 1144026463994478597) (lf 105014166282391) (lf 105014166282391)) (node (lf 4094107681) (lf 113262180548666) (lf 4094107681) (lf 4094107681)) (node (lf 14832836769) (lf 1022408385615937568) (lf 14832836769) (lf 14832836769)) (node (lf 3293453) (lf 6936723451720333836310) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548871) (lf 3211553) (lf 1153029266813255702) (lf 548871)) (node (lf 1319065) (lf 125353386082388) (lf 1319065) (lf 1319065)) (node (lf 97926681079912863791333380) (lf 7896134317226884448332) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 747687704741068836) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7379454317793767374980) (lf 3342673) (lf 8117360117232259432486) (lf 7379454317793767374980)) (node (lf 102266058326154) (lf 138549069316140) (lf 102266058326154) (lf 102266058326154)) (node (lf 44535388921869) (lf 16912449620) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958115) (lf 1022424879901212728) (lf 1958115) (lf 1958115))) (node (node (lf 14161191059) (lf 3359103) (lf 1153042463503122492) (lf 14161191059)) (node (lf 134702859493557) (lf 1144014369366392876) (lf 134702859493557) (lf 134702859493557)) (node (lf 16174948497) (lf 1022435872064864268) (lf 16174948497) (lf 16174948497)) (node (lf 9445818463007429755056) (lf 140753059471464) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671579275) (lf 1144013269854748677) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029082) (lf 9298140896832749518900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294605) (lf 720658410395402262) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852565098911132447113276) (lf 6789122476433113088020) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335435) (lf 3391789) (lf 1153035864151556122) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 14362386518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 9298122895628379537484) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798886) (lf 1044925280483565604) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 3473755) (lf 8560118009296671146032) (lf 13624369291)) (node (lf 4228210703) (lf 1080966175754420282) (lf 4228210703) (lf 4228210703)) (node (lf 114912724033677) (lf 131956025983066) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 1022425979681292348) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237015) (lf 119857371734106) (lf 1153035867104346182) (lf 1237015)) (node (lf 31339772698647) (lf 131948912214060) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 792711606386950158) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 7231916387398939181068) (lf 2007251) (lf 2007251))) (node (node (lf 12684894363) (lf 927843786745823290) (lf 12684894363) (lf 12684894363)) (node (lf 139100906021045) (lf 112162400469046) (lf 139100906021045) (lf 139100906021045)) (node (lf 1794263) (lf 972859989528608790) (lf 1794263) (lf 1794263)) (node (lf 17114718399) (lf 7674674278363839266836) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 188423) (lf 3359035) (lf 1153022670414479392) (lf 188423)) (node (lf 1035920284480454790) (lf 1135032459483644004) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 963883575726997582) (lf 5973286981) (lf 5973286981)) (node (lf 62129454227529) (lf 1022435873809694758) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7600770206283894702214) (lf 3178857) (lf 1153040263674527792) (lf 7600770206283894702214)) (node (lf 131953274978448) (lf 117658348077140) (lf 131953274978448) (lf 131953274978448)) (node (lf 114912858300615) (lf 138554572243056) (lf 114912858300615) (lf 114912858300615)) (node (lf 909415) (lf 891820485003231300) (lf 909415) (lf 909415))) (node (node (lf 118209782210711) (lf 112159112134700) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 1135039055815114796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 140752723230734) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564533) (lf 7305586271203111387150) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832607381) (lf 112159112200268) (lf 14832607381) (lf 14832607381)) (node (lf 140200551866527) (lf 131953610063926) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810649) (lf 1022424877887946778) (lf 1810649) (lf 1810649)) (node (lf 3547567) (lf 1153040261795479572) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598057) (lf 3342661) (lf 7674638258362913259556) (lf 598057)) (node (lf 11879653543) (lf 16912539772) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 139651802185806) (lf 1663051) (lf 1663051)) (node (lf 1080992019110232232) (lf 1022425978875985968) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10805715087) (lf 3359091) (lf 1153030368606601272) (lf 10805715087)) (node (lf 12550824099) (lf 16912728188) (lf 12550824099) (lf 12550824099)) (node (lf 12396576851988690042896) (lf 738667311346778124) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303419363537) (lf 1044943972181237830) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5973155865) (lf 139646903238700) (lf 5973155865) (lf 5973155865)) (node (lf 101717040857256) (lf 8855355988668131672116) (lf 101717040857256) (lf 101717040857256)) (node (lf 1549287205854838808) (lf 1022420479438716948) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16577781975) (lf 7674674275065304383502) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819112095) (lf 963883579015348302) (lf 12819112095) (lf 12819112095)) (node (lf 1441185969645944864) (lf 1135009369000935482) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 17248755921) (lf 1022418281220735008) (lf 17248755921) (lf 17248755921)) (node (lf 3244303) (lf 6936804516513626652694) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3326241) (lf 1153049058022850582) (lf 286739)) (node (lf 2885984291) (lf 1106004) (lf 2885984291) (lf 2885984291)) (node (lf 125907840344261) (lf 963882476215369804) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644037) (lf 828752498033885220) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 2885787659) (lf 3408215) (lf 7010591501604692099110) (lf 2885787659)) (node (lf 33538393350157) (lf 927840489888661556) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928820162629) (lf 119861129461846) (lf 59928820162629) (lf 59928820162629)) (node (lf 1859755) (lf 972878681226281016) (lf 1859755) (lf 1859755))) (node (node (lf 12013756563) (lf 3473791) (lf 1153035866567475262) (lf 12013756563)) (node (lf 103915996881045) (lf 1144016568389681196) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 140746884407308) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 1152999579327774732) (lf 958515) (lf 958515))) (node (node (lf 14698111123) (lf 927841587722567734) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 9371981916323250487348) (lf 1548349) (lf 1548349)) (node (lf 1567303803656110156) (lf 747680008159674390) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 9445872513900345131196) (lf 8117288049742616723476) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597603) (lf 3408175) (lf 6789149504627947126816) (lf 1597603)) (node (lf 810740302977712260) (lf 1080983766396960858) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023109831) (lf 9298140910026889052236) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288167) (lf 792724800526483494) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9887797105876965343236) (lf 3318163) (lf 7305757426680649449520) (lf 9887797105876965343236)) (node (lf 11142328850567259275278) (lf 927853684028194892) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 8707854109071898132676) (lf 139652607492186) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980517101) (lf 1022435875286089788) (lf 16980517101) (lf 16980517101))) (node (node (lf 10256777027746147745798) (lf 1294469) (lf 1153042464845299792) (lf 10256777027746147745798)) (node (lf 101717107957911) (lf 1080981565829988396) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 846754801915494414) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023603) (lf 1153022669072302092) (lf 2023603) (lf 2023603))) (node (node (lf 14832328853) (lf 963872583899070522) (lf 14832328853) (lf 14832328853)) (node (lf 1564735) (lf 1080963973643927606) (lf 1564735) (lf 1564735)) (node (lf 1761487) (lf 1044959918186889238) (lf 1761487) (lf 1761487)) (node (lf 17249067249) (lf 1153022669609173012) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1237127) (lf 3506491) (lf 1153029267484344352) (lf 1237127)) (node (lf 1384489) (lf 15436128358) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 1144027563506171982) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960348811304) (lf 140752723427366) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1187857) (lf 3309929) (lf 7010609525898806263864) (lf 1187857)) (node (lf 1466419) (lf 138549069316180) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 137998642208788) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194343) (lf 1022435875822960708) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551489900678) (lf 117656670355500) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 1144052852273938476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134423) (lf 693635713119502356) (lf 14430134423) (lf 14430134423)) (node (lf 16443547829) (lf 6789122473134578204686) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282853200020) (lf 963882479503720524) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1144019321196298398) (lf 918836584202731578) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1777873) (lf 1022438072027676698) (lf 1777873) (lf 1777873)) (node (lf 3227913) (lf 6936669408524805292054) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384583) (lf 3260743) (lf 6936804524210208047140) (lf 1384583)) (node (lf 12416524453) (lf 17046757502) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 1135024762163740756) (lf 13893214411) (lf 13893214411)) (node (lf 893003) (lf 990888681689284656) (lf 893003) (lf 893003))) (node (node (lf 11879456909) (lf 3539315) (lf 8560262128882793775160) (lf 11879456909)) (node (lf 29140480991253) (lf 837768490630152236) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448525) (lf 792710506875322380) (lf 14027448525) (lf 14027448525)) (node (lf 141303419347153) (lf 1022435876628267088) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14563877015) (lf 98964972666932) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 113261777895476) (lf 101716906541208) (lf 101716906541208)) (node (lf 1794139) (lf 1022425976996937748) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 8117423154432903200782) (lf 1040507) (lf 1040507))) (node (node (lf 105014032031887) (lf 1080977169327194190) (lf 105014032031887) (lf 105014032031887)) (node (lf 13356277955) (lf 117660227125306) (lf 13356277955) (lf 13356277955)) (node (lf 1153042465383121056) (lf 882793494539173920) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3227925) (lf 1153022669743390742) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 7010591495007622332442) (lf 1204357)) (node (lf 11476983971) (lf 139646433132551) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 1080976068271833164) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 1022424878559035428) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9597722763) (lf 3211609) (lf 8560136018197622521894) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1135006072748081204) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 126458199326806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1044959920468590648) (lf 1941613) (lf 1941613))) (node (node (lf 10182836929063844724740) (lf 10604290092) (lf 8560181070686570725444) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 13690830892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 675618016075104270) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 6493947545257412608012) (lf 974899) (lf 974899))) (node (node (lf 102815008776339) (lf 981884783251111990) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504365) (lf 139650057355316) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810651) (lf 846759199962005526) (lf 1810651) (lf 1810651)) (node (lf 2089087) (lf 8560027921910960783380) (lf 2089087) (lf 2089087)))) (node (node (node (lf 303109) (lf 3473717) (lf 8560081971703559094304) (lf 303109)) (node (lf 1026919682362613892) (lf 1144034160575987717) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489772093574) (lf 8855473095452583051340) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394310) (lf 846767996055027750) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112709673787531) (lf 3424613) (lf 8560136023695180660784) (lf 112709673787531)) (node (lf 401449) (lf 1035940075085283404) (lf 401449) (lf 401449)) (node (lf 8707854107422429315212) (lf 131956697071716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484301) (lf 1044959920737026108) (lf 16980484301) (lf 16980484301))) (node (node (lf 87421443301523) (lf 138549069406332) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107859607) (lf 1135026961187029036) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788950) (lf 1022424877082640398) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1859763) (lf 1153035863212032012) (lf 1859763) (lf 1859763))) (node (node (lf 10805747853) (lf 12482723845) (lf 10805747853) (lf 10805747853)) (node (lf 516151) (lf 117659958689846) (lf 516151) (lf 516151)) (node (lf 1695903) (lf 1022407285701640218) (lf 1695903) (lf 1695903)) (node (lf 3187075) (lf 1153024868632461332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 204807) (lf 3408193) (lf 1153042461624074272) (lf 204807)) (node (lf 7046766631) (lf 1144040758115811430) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 9298140911126400680014) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 1022420481317765168) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5435957263) (lf 3457387) (lf 1153024871048380472) (lf 5435957263)) (node (lf 3959840803) (lf 1135024764445753430) (lf 3959840803) (lf 3959840803)) (node (lf 13893198023) (lf 666609717308719116) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 1044959921273897028) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797335) (lf 125353251864620) (lf 2214797335) (lf 2214797335)) (node (lf 3825655849) (lf 837768492375031860) (lf 3825655849) (lf 3825655849)) (node (lf 16577650839) (lf 738671709393289236) (lf 16577650839) (lf 16577650839)) (node (lf 8523800663) (lf 1153011674090078222) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521357615255) (lf 13690830855) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228325425) (lf 9298077849736501100602) (lf 4228325425) (lf 4228325425)) (node (lf 1712289) (lf 140752723329050) (lf 1712289) (lf 1712289)) (node (lf 3178765) (lf 7969714098252183502870) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384581) (lf 3457357) (lf 7674701308757696561188) (lf 1384581)) (node (lf 15637881001) (lf 112160789856300) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 1135026961187029076) (lf 13893198019) (lf 13893198019)) (node (lf 909355) (lf 140749300326448) (lf 909355) (lf 909355))) (node (node (lf 14027202705) (lf 3219847) (lf 1153049060304551992) (lf 14027202705)) (node (lf 33538661720085) (lf 981883680853491756) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448465) (lf 846753702403866636) (lf 14027448465) (lf 14027448465)) (node (lf 141303419314353) (lf 140752723771472) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12416458905) (lf 981883683739484212) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 981883680853753908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388745191374874) (lf 1022435872601735188) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2089211) (lf 1153035863346249742) (lf 2089211) (lf 2089211))) (node (node (lf 10671546511) (lf 1144027563976278094) (lf 10671546511) (lf 10671546511)) (node (lf 14161600707) (lf 9371927876426256826426) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 1022431475360464928) (lf 811043) (lf 811043)) (node (lf 3162391) (lf 7969840199041750106134) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 90119) (lf 3162395) (lf 7674701301061115166742) (lf 90119)) (node (lf 158331889188880) (lf 119852807913479) (lf 158331889188880) (lf 158331889188880)) (node (lf 55530505183301) (lf 138550948364346) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1044959918857977888) (lf 1876069) (lf 1876069))) (node (node (lf 1384601) (lf 3211601) (lf 1153049058962374692) (lf 1384601)) (node (lf 483371) (lf 126454441230380) (lf 483371) (lf 483371)) (node (lf 8043708269824413548682) (lf 16107044948) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941731) (lf 1022420481854636088) (lf 1941731) (lf 1941731))) (node (node (lf 10134659219) (lf 3473789) (lf 8117504244514963456060) (lf 10134659219)) (node (lf 99517816152213) (lf 981884780365135916) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432081) (lf 1022425976460066828) (lf 14027432081) (lf 14027432081)) (node (lf 8892402629997261095088) (lf 1044959922884509788) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1270046982567772170) (lf 12080021511) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 105015911276715) (lf 1144013269855010868) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698504347) (lf 140752723279892) (lf 14698504347) (lf 14698504347)) (node (lf 14020088513050675347516) (lf 6789077440436839301140) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335431) (lf 3309863) (lf 8117414153830718210074) (lf 1335431)) (node (lf 55528894308389) (lf 1035945571099918422) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 8486466156383682871372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 972867686110003236) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3359067) (lf 1153035864956862502) (lf 11476787339)) (node (lf 4228259879) (lf 12215107638) (lf 4228259879) (lf 4228259879)) (node (lf 112713566560397) (lf 139652339056726) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 882808887701962812) (lf 8389501029) (lf 8389501029))) (node (node (lf 12147925139) (lf 113260301967438) (lf 1153040265016705092) (lf 12147925139)) (node (lf 31339772796951) (lf 1035941170838618156) (lf 31339772796951) (lf 31339772796951)) (node (lf 51132995624981) (lf 1022407284896333838) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023669) (lf 1153011673955860492) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539877081226) (lf 1144014369836744758) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107757) (lf 9297996782744185028662) (lf 8389107757) (lf 8389107757)) (node (lf 1810637) (lf 891795196235792406) (lf 1810637) (lf 1810637)) (node (lf 14093884496544902529086) (lf 1153018271562596372) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1613957) (lf 3277113) (lf 7969822190140798730272) (lf 1613957)) (node (lf 127005875314855) (lf 15301640199) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286983) (lf 138552156323916) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 1022425978204897318) (lf 1908841) (lf 1908841))) (node (node (lf 5301739535) (lf 3424615) (lf 1153029268558086192) (lf 5301739535)) (node (lf 62125695672337) (lf 13825720398) (lf 62125695672337) (lf 62125695672337)) (node (lf 12322920481182758551622) (lf 138553901154406) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 925807) (lf 1022424880303865918) (lf 925807) (lf 925807))) (node (node (lf 118209782161559) (lf 100064484048940) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 15435874348) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384967) (lf 990869989991612430) (lf 14564384967) (lf 14564384967)) (node (lf 8389566549) (lf 7010429358823966933006) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832607393) (lf 1144016568994218042) (lf 14832607393) (lf 14832607393)) (node (lf 8523341879) (lf 125356540198966) (lf 8523341879) (lf 8523341879)) (node (lf 17114521759) (lf 846761398985261082) (lf 17114521759) (lf 17114521759)) (node (lf 3449251) (lf 1153029266679037972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598033) (lf 3227973) (lf 6936768495413189017636) (lf 598033)) (node (lf 7046832169) (lf 16912449541) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 9298194954321929224270) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110461608) (lf 882802290632196144) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5436088337) (lf 3408241) (lf 1153025970560024632) (lf 5436088337)) (node (lf 12550856883) (lf 1144039660281905252) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 1022401787203895308) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 1022435875957178438) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893717) (lf 360455) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974313) (lf 918833285667848244) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106603545) (lf 828743701940862996) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783975) (lf 7674638246268285353998) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805829783) (lf 1144026464464650316) (lf 10805829783) (lf 10805829783)) (node (lf 4094042145) (lf 981886979388637242) (lf 4094042145) (lf 4094042145)) (node (lf 17248788689) (lf 792721501991600160) (lf 17248788689) (lf 17248788689)) (node (lf 3326221) (lf 6789194535126662774806) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3244321) (lf 1153030366324899862) (lf 155659)) (node (lf 1319057) (lf 131950455947348) (lf 1319057) (lf 1319057)) (node (lf 97926681115941660810297348) (lf 113263388508236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 1022408385884373028) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1138699) (lf 3424597) (lf 8560081975002093977638) (lf 1138699)) (node (lf 24741897609229) (lf 139648580960300) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 17046683732) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958091) (lf 891813887933464632) (lf 1958091) (lf 1958091))) (node (node (lf 10403111059) (lf 3383707) (lf 1153049060572987452) (lf 10403111059)) (node (lf 101716973625493) (lf 102260219002924) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855378520966094717072) (lf 1022438071088152588) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974965) (lf 5903597691702104670220) (lf 974965) (lf 974965))) (node (node (lf 12550660251) (lf 1144013270325116980) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150619963546) (lf 125356405981236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605909) (lf 1022405086409916438) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653501) (lf 6936696429023057936404) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597579) (lf 3440941) (lf 1153049058291286042) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 1135024762902249558) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 8412697194487219961932) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563297027211302) (lf 1044959919126413348) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 1153022671488221232) (lf 7453250302387237781643)) (node (lf 4228177935) (lf 12483543098) (lf 4228177935) (lf 4228177935)) (node (lf 121510062301325) (lf 9298239996915272777818) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389500973) (lf 936852083230507068) (lf 8389500973) (lf 8389500973))) (node (node (lf 47832447000599) (lf 125354929856612) (lf 1153042464174211142) (lf 47832447000599)) (node (lf 65424767508503) (lf 688172) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610133) (lf 1022413881966198798) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007219) (lf 7674638245168773726220) (lf 2007219) (lf 2007219))) (node (node (lf 14832378011) (lf 927843786880041018) (lf 14832378011) (lf 14832378011)) (node (lf 16980091067) (lf 8043708257722201391158) (lf 16980091067) (lf 16980091067)) (node (lf 1794255) (lf 1022435872735952918) (lf 1794255) (lf 1794255)) (node (lf 9445881521099734106302) (lf 7969822183543728963604) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 319495) (lf 3391803) (lf 8117414157129253093408) (lf 319495)) (node (lf 8486322021408760414342) (lf 1144039658604183652) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 1035941170838667342) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 1022438072832983078) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 927820697673220230) (lf 3211625) (lf 8560280138883256778800) (lf 927820697673220230)) (node (lf 16107577488) (lf 119857371365460) (lf 16107577488) (lf 16107577488)) (node (lf 14027448523) (lf 139654083887216) (lf 14027448523) (lf 14027448523)) (node (lf 8523735119) (lf 1022425980218163268) (lf 8523735119) (lf 8523735119))) (node (node (lf 6715326495144419672198) (lf 112159246352428) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 1144046255204073516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 140754333843470) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 1153003977508569102) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832607373) (lf 112155823800327) (lf 14832607373) (lf 14832607373)) (node (lf 140200551833759) (lf 138550679928886) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810641) (lf 1022425977399590938) (lf 1810641) (lf 1810641)) (node (lf 3383707) (lf 1153042460818767892) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 8117360116132747804708) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 17046683653) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 1026938369496236116) (lf 5302231115) (lf 5302231115)) (node (lf 1080992018976014504) (lf 1022431476434206768) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11879456911) (lf 3391859) (lf 8117504242315940200504) (lf 11879456911)) (node (lf 12550824083) (lf 17046945918) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 1022407284762116108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363505) (lf 1044959921408114758) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893333) (lf 139647037456428) (lf 10268893333) (lf 10268893333)) (node (lf 101717040857240) (lf 112162266251316) (lf 101717040857240) (lf 101717040857240)) (node (lf 1549287205720621080) (lf 882786897469407252) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 16577781943) (lf 1153022669206519822) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421577519247) (lf 981897977524863054) (lf 87421577519247) (lf 87421577519247)) (node (lf 1441185969377509408) (lf 1144016568389894202) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 14564335777) (lf 846764697520144416) (lf 14564335777) (lf 14564335777)) (node (lf 3260687) (lf 7674674279463350894614) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548899) (lf 3178789) (lf 6789122479731647971354) (lf 548899)) (node (lf 11208532131) (lf 138547525812308) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 981896874993287244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644005) (lf 1022418281489170468) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5033271307) (lf 3424599) (lf 7231952430489609371686) (lf 5033271307)) (node (lf 33538124849165) (lf 98966650388532) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 9298140915524447191126) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 1022435875017654328) (lf 2056363) (lf 2056363))) (node (node (lf 14161240211) (lf 3506559) (lf 1153040264614051902) (lf 14161240211)) (node (lf 134702322458773) (lf 112155823800364) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107619411) (lf 140752723214348) (lf 6107619411) (lf 6107619411)) (node (lf 1007735) (lf 6936642381429482881036) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 100064484294710) (lf 12550627467) (lf 12550627467)) (node (lf 4094124085) (lf 131953475846196) (lf 4094124085) (lf 4094124085)) (node (lf 1567320846287716428) (lf 792716004433461270) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 9445872513900345000124) (lf 1153009475469443092) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 6789194540624220913696) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 14630821978) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7896134315035445444742) (lf 9371927886321861476428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 1022413883576811558) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 7674692308155511570480) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 112160789921868) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 9372081016405773746266) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 990895278759051324) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546404981246148614) (lf 1294343) (lf 1153049061915164752) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 14362001452) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1022420479036063758) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 1153024868095590412) (lf 2056419) (lf 2056419))) (node (node (lf 12684845197) (lf 981886982408585274) (lf 12684845197) (lf 12684845197)) (node (lf 4228341815) (lf 12214501430) (lf 4228341815) (lf 4228341815)) (node (lf 2089175) (lf 720660609418657818) (lf 2089175) (lf 2089175)) (node (lf 17249050865) (lf 7231970434992514236436) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1368199) (lf 3522875) (lf 1153030366995988512) (lf 1368199)) (node (lf 2751782949) (lf 15436144742) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 8043744299713359953998) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960214593576) (lf 828759095103651888) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1140973581) (lf 3342697) (lf 7674692312553558081592) (lf 1140973581)) (node (lf 3691421747) (lf 139648580960340) (lf 3691421747) (lf 3691421747)) (node (lf 114912858267791) (lf 138001326563388) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734831) (lf 990899676805562436) (lf 17114734831) (lf 17114734831))) (node (node (lf 7896026205551422750854) (lf 117656804573228) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 100067638165556) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1022401787740766228) (lf 118211661586583) (lf 118211661586583)) (node (lf 138554908639412) (lf 7674566188674247294990) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 990895282853200012) (lf 981896877879017548) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 139650796044446) (lf 7896125300132025040954) (lf 139650796044446) (lf 139650796044446)) (node (lf 2105561) (lf 1044919782925426714) (lf 2105561) (lf 2105561)) (node (lf 3260681) (lf 6493974572352735019030) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646727) (lf 3293511) (lf 7231952429390097743908) (lf 1646727)) (node (lf 15637749925) (lf 1144052852743716988) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 1144031961552699476) (lf 13758980291) (lf 13758980291)) (node (lf 892971) (lf 1022438073504071728) (lf 892971) (lf 892971))) (node (node (lf 14026940557) (lf 3252619) (lf 1153040264211398712) (lf 14026940557)) (node (lf 33538930286629) (lf 918833285130780716) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178595533) (lf 1022413881831981068) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347121) (lf 990906273875329104) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805780629) (lf 98965106884660) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 9298086853637220974644) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 936830092997951508) (lf 51133398278171) (lf 51133398278171)) (node (lf 1007707) (lf 1153025967741452302) (lf 1007707) (lf 1007707))) (node (node (lf 10671579279) (lf 13825515598) (lf 10671579279) (lf 10671579279)) (node (lf 13624713411) (lf 9371909862027747311674) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 1022424878290599968) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 7231970436092025864214) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 7674674281662374150170) (lf 1335429)) (node (lf 12013854883) (lf 981902372551442439) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649892996) (lf 13690896460) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229092) (lf 1022425978070679588) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403029131) (lf 3227993) (lf 1153024869840420902) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 1144013272002838580) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827885064449117683724) (lf 9371981935014948159574) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194661) (lf 140749837197368) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182981044251920580612) (lf 10604306476) (lf 1153030369411907652) (lf 10182981044251920580612)) (node (lf 9002839869819446395028) (lf 1144026463994478636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569923) (lf 1022399588314824718) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 6493974566855176880140) (lf 811091) (lf 811091))) (node (node (lf 102815008776331) (lf 1035927978779656246) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570860085) (lf 9372080995515052818484) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766861) (lf 1022420479572934678) (lf 139103053766861) (lf 139103053766861)) (node (lf 1720444884832141422) (lf 6789149498030877360148) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 565253) (lf 3408183) (lf 1153018272367902752) (lf 565253)) (node (lf 1368103) (lf 1144034160575987719) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 126457528238156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 1022420480646676518) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13758472331) (lf 3457381) (lf 1153024870511509552) (lf 13758472331)) (node (lf 401425) (lf 13691502668) (lf 401425) (lf 401425)) (node (lf 8707854109071898083468) (lf 9372026978707803340900) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 140750105632828) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 139648581017726) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 1144034160575987756) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419007622332438) (lf 1022425976594284558) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1728691) (lf 1153042460281896972) (lf 1728691) (lf 1728691))) (node (node (lf 12684894357) (lf 12483338298) (lf 12684894357) (lf 12684894357)) (node (lf 8523341879) (lf 8486484158687564480566) (lf 8523341879) (lf 8523341879)) (node (lf 2089119) (lf 747682207182929946) (lf 2089119) (lf 2089119)) (node (lf 3195139) (lf 7305766418486741418004) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335879) (lf 3522881) (lf 1153049058693939232) (lf 335879)) (node (lf 3288670245) (lf 1144040758250029158) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 9371927887421373104206) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404841) (lf 846773495223779376) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214731789) (lf 3506539) (lf 7674701319752812838968) (lf 2214731789)) (node (lf 12282405043) (lf 14631026778) (lf 12282405043) (lf 12282405043)) (node (lf 113813078204559) (lf 1022398488668962828) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 140750642503748) (lf 1974385) (lf 1974385))) (node (node (lf 3825410071) (lf 131948911886343) (lf 3825410071) (lf 3825410071)) (node (lf 3825655833) (lf 102266661453876) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 1022407285298987028) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 7674593210272011567118) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521357615247) (lf 13691314252) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228325409) (lf 9371864826031473524794) (lf 4228325409) (lf 4228325409)) (node (lf 2105505) (lf 738678306463055904) (lf 2105505) (lf 2105505)) (node (lf 3195149) (lf 1153009475603660822) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646725) (lf 3490125) (lf 1153025969217847332) (lf 1646725)) (node (lf 8560118009301034123428) (lf 113260301500460) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698537163) (lf 1144034160575987796) (lf 14698537163) (lf 14698537163)) (node (lf 811051) (lf 140752723509296) (lf 811051) (lf 811051))) (node (node (lf 1204243) (lf 3375485) (lf 8117423179721670639676) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 12080021548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178595473) (lf 1022420478901846028) (lf 132505178595473) (lf 132505178595473)) (node (lf 132506789224625) (lf 1022438076188426328) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563942553) (lf 981883683873701940) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 1026919677798547508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584816600607743361050) (lf 1022438071625023508) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 1153040261392826382) (lf 2056411) (lf 2056411))) (node (node (lf 12819095703) (lf 1144027564110495822) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 125356808634426) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 972865487086747680) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 8117414151631694954518) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p37333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa141d086d1121b243442687a18eea1e8438e837aa48322242784837921e20da91fd16911fd48ee3bc83b7239917262e48a9a818f031c918cb9d0b7e2a6a900d1f70d35474e2fc91d2a2c71d6c364879e9faf03bc06649838d261cec2c4483791fe48c2315c4230c551f3e32486e68f9309e41ba47c78b5e2dd23e2c4f709c91e9e1d383ef85720fb2120c475096904be231808c818f2a6c1e086d10eea48ec5ab875f0f4e24443e288a9018e04ba098c7810a3e0e4429082ed05de4802097c5bd0b6616e45ba8b8b171211cc28b857a818f090491d87750da20f045ab875f0f4e24443e2890d0f9e216c45485b3171616e45c485170b7a2dd42398581030a0db42c589150f9220dc415837715fe0a0c15c91cf22c60acc0f681ff0132031c57f82b9030a075c05887c7074e2e6c7eb83ef130604bc0988207247b061c405880791f6201a4c1cfe713063fd27ebc32d07ca3f7c7eb89838f6e0b2a3e3c2b905061d7c3ba9145053e0cb435286af20062e5c1afc7b7173509063ba86d1078248ec5ab875f0f4e24343e7885b0b662e2c2dc8b890a2e16f45ba89150f9220dc48987c7112e261c4c1839515fe0a0c15c91cf228a0acc1f68241065a0d7c063853d0a7e081c2238811240f46d403751638b16458c903451f8f021a64144828b0a3d48ee46d89150f9220dc48887c5115224343e7885b07920b9c19283c10da21dd43c085bd0b6616e45ba8b8b171211cc3ae85170b0206141c9921f05020e5457f82b9239e451415983ed04b605a40638845840e0d9440788f71089236e36891f49103236c4818880909322d442452398c6e19aa91bc7cf105548d639a838aa4671b0c3cf48dd91ba1a0a918d2150f0d48be3b9875d0f4524063e28900a45b13a437451db85ce476a915c505097547963bb84710d5a4792914c7830f71489e0c7921ea40f481c5cd48a7921e229a3d2c7750f49489636787a4a2c71e048b152239202240c42e5221821e055a90fc78105ce0f241c642cf84f60b22165c2cf01060b2a90ec771029a0d52240c6d10eea1d7c1e387a088fb120423e8036a4371dd43c29219a3b2485e3ba875b0d921e82317c5f90c5d48563a38b82a4271ec43d7521184e209ac30f520fa2961e7a906c7cf11b21a0a905c68311fe243c46c48af8c02181412647cb8f9622ba904c6ad0b224812903c58f170548163ba87130f0a457647f87cf114e24348ae471388e61b3c3ba870f0e261e7c8b3857aa407240c4545201890a120c01b51ff88f611dc01b51fd8f3e459e8b388a8a3f702b41ff8117006d47e616286e6918f231c48951f78c06181401b51f58eea0f043d251f38eba1e7a43ec8eb10f947c62d286bd0f3147be37391ed9202240c47347bd8f7a1fa406451eba28223928f4c90f11c9479e28a858d0af5479648887c5115224343e788ff0b221e14389857aa3c71b0c8f0c7750f41477e27391dd85761ba28edc771029a0d3a8ecd1c11219473e3ba91ce918f23e446351d7850e0ac28eac28305760ac21b7c36f0d05474e211862ea39f0a0c1e091cea3771e9c8dd82b0a3a31a0c45688eb11b9473e3d389150f9220dc15c82b0a39b0b6c1bd51cb8a2614ea3cfc7750f3d47262c68b82a38f229c487887aa38b06041ba51c3914e470648788fea37f23ac41b51bd8eea0a1c1e282b50f4e46ee41b88eb122946e6083812a8497015c12551b780de211c8dac8e30fad46ce175874102260d3a8d8c3f508710c8e022826b042e08e218cc3190e5e0c8a8d7c05704da092a8d6c33b06e546ae3f991a991fa20328d3c10d02161d028d2c2e10715468e0a7877102a1412e2ef85dd0e1115062a085490e8140f6825903704d240f2825c26504ce412a8d0c04302f202328cfc63708ba462231cc6010c721a6a8cec217046e08d48cdc7550639466610b8236a32f0c7418c875504ee19aa8cac05907f611d421b44dd89ba0fec21b519387120874146513da27a464c21e843b09a60fd425a519388ae116425a513d89ba44f28c8c6dd231f11d434d518d80260004298840aa313015c8c4518b80ae09bc0465189849e00d421d51878ab2154c3a0518580b21174046505fa0be1b8c82c51838f523e5a8c0c7a9207d45fe300877d0ece1d028bec1a9035a0c828bdc1bd03860c828bcc6fd06e60224336517788ce1bec336481991fa20628bac26b00ae085c127517380ae09b412851718026001c000806f084a1f44437c8fb10dd45be280808ca2db1dec35c87510f2945ae233808c8ce719cc3c688ff0f9e2134476837b0cfe1c92339c6730cee1c941bd885191e223e442848df90fe1a0c3e588dea2d3243c42651678f8a24428b2c775078a1b4414387a522ae0dfa8a9c5f70e9a1aac8a9461d8bfe18728b1c38d071e1cbc345879aa2c31dc43a0515f856e0a7a8aec7750d9e11cc3cf871b0af5217e48c83ed0f9b1f3442f515b8f1619dc1bd51598e921abc1d48786a2af2444427c903109d455616c837aa2a708a4308515188c619b28a7c775114e22a43e787c511fe24443c286710f3d45363ba86d105061e848a5c683229324441b7c90311b50db61b7808706d9451e3bb85150b1e15ea8a2c2b90da20f041f587a12287216c8a0c90f121944fe35783a70f1514862c4873f0721147e2c4851f0a4200da89ec3fb087d199e040808705a51996332808b0ccd) (ReplayFast.packedGroup 6 0x23b4392468391c21a0a037c7db00dd1f4e3ec806e8fa31f4c03747c18fa201ba00cc7c100311f0e3e180188f7f1efc00c485790ae218448c91e09153244448188a90b0148963ba922486f71de41bd437d8ef20df21c0c77907011e163b987848f1b1dcc3c6478b8ee61e2a2c0c7770b0115ee3bb857a8afb1ddc2be457f8eee15fa307c5f70c1d18462fb8610a563016495844cd80b213328d4c0552351425e3be90969faf014c7eb52858c024a1294dc6b72535468e02a91a2a5a309ac12552118bfe48428dcc043237146c602c91b0a443015491051f18ef647c2967c6cf23e546963c091a489bb016426e519984d646628c9c0ab2325467e138919ea2ef09f48bb424d80ae0932127c057049d094e02b82528877016421d443f80b210fa21cc059087110de02c8436887b016421e47af8efa1eba128c05704a108de022823687271e041c945898efe16223cbc77b0f2d088e30282228803180c20040cf80a6033a069c05301a51916300864482a301540a8415380aa054a0abc05502ad055602a815481a3014c06840cb80a6032a066c0530199030e02080c28257010c095414f80aa053a30fc5ff0c3d188e2ff86228c87180432146418c02190231fc6010c7d18f6300863c846b011411a423d808a08f211cc045047108ee022823a8833011c20c4417808e105a20ec0470839106e023841a883f011c20f438b8f020e2a1c6c78107190e3e3c0838e87231e041c851598ee64562310c5ff0c4118962ff86248f371dec3cd47998ef61e623cac77b0f291e4e3bd8792a55b1dcc9564fc1808a3f024c1c77f130522be02b88ae9e4f0a541488f268f771eec00c52cd81d24b1a965c0e501d24112964c4c109e14b1e2229276a58b032c05392c381521a6a960c06f023a1fcc3e94b4d85820ae45a652bf8876180c1fe8740a57b1d0408c80aea5771a5414582890e82146e28d851d006d02be34a8693015e47da95cd08b21520cb47f452b7a0a243741f490bea56b0ffc243802b0a454ace0ed81d5013e030a316c6c90c59133626692b187f610e2957c6ab04520a7290ec2e707924872956c7770eea32da955cf770552428a954c18106d53f0603a802704713d1e7a38fc1098a3efa953c05500ae0d52951c5f90d9a1d8c95152a5850e4a861e292a0a547090c31652a18da224363b9890ca46f26ac2c989b0909b48dc426529f8e8a1a9c3c3c7730f0d20f641e883191d620c294ed07b1f7a0bec86e529b8082011c28284bea0c311cc8a348cb900e061a421c3bd05ae0d642fb86cd0ec6090c83083330c8e210c316886111951e263b98788a2ab0a1c8aa52998daa1c1294bc2b9045241ca8e0c3cb212d24363c391c11219220e4758882a52b242c3e683eaa4331dcc90c8786917b08a445e528f90824a3a949c043008a0b841d58320917f22fc475883ca5230a141cc923a917b1d342fb86ab05720a0c1d1860f053a20be45e88f9105d4a0615c9280a51f0b5c1ac8332a51b1a44384485190a21c92945c2571ca549ae935806ea51301bc93580baa50f01e403e82c8a12f1b5c3d75061808a011c83090990c12425a942c6d50c7d4a0e8b4885aa5030a0c158527f85ce0d3293ec8eb117d1ef602587bca4f7222c47188108fab23dc3ea806ea4f322341038859102949de2789249a49201ba927c06f249e08aa93ac8bd11f22412939c173011949c644d87fd91f61ff2937c17d24a923be48188ef0e491f5e3eb806ea4bf081c92f88008fe723f43f9526d889a15ba935d25b0fa549a60808134a35305d40a747dfa3521f7a933c50d011949963a688f191f223c4392489f91ee227a931c80b0fd323ec3f45261913e497e47b880e974f0eec1df8ba6a4bb221c92dc8fd0fbd49660a68350a4af05fc92ac0f90119494e1d0839f1285494607d808ca49f20643e947d78fae047c47187f6a49b15bc8dac06f236a2282924d2490fa9492e44f924991ee222291ac2790591206e47b881aa41f293c528808ca3eb1df48f4c78107ad45268a183ea91b306040464897a28e1d1c33a8784906f0dfc41b85809103097c115487b85de0bb48ff483790ae218445847c78efa1d9c36d87ae893f127c0638b5e8b8748d43d744c791f2225a24fc83717361af45b784c71716127c23787c6893f20dc5cd8aff050a1ae45c785f70d7a2dbc35a8b970ef21a742e18b750d8a13a434188d9121e22e443d88e50dd22e0c3a584090c220a4c24f45c3898e2e2c41b8b9b15fe0a1435c8b8f0bee1ad45cb87790d3a170c5ce86c30b931a0c8a491f4898f17245c484c70b6a2dd2263c5c9171220dc5cd86bd16de11c457f82850d722e3c2fb86b5172e1de434e86870d0a1b1427484c70d06108446c890f11ca1b94323864917261db431e45c9906e2e6c35e8b6f08e22bfc14286b9171e17dc35a8b970ef21a749078b9d110217245ba86c509d21a0c37291e911b1172634e8779106e2e6c35a8b970d722e3c2fb8aff050a1af45b78471241e17245ce4881906e2e6c35e8b6f08e22bfc14286b9171e17dc35a8b970ef21a7434386850c8e19245c987670c7a108426385bb16e9131e36284e90d062204263520f8d861d74907524781fa0232921c86110ad20de41b8afe90832104464c8eb119120de3bc869d074220dc92151cd8ef20f0c8e6524585720aca921ca9b248616fc5ce5243878a)) (q (ReplayFast.packedGroup 6 0x214c48a87a0a79b1c6439093cba3c24f268ab837aa78f09cc11c51efa3de1e129e2c31d06424ece13a8236825f011c097527788a2039c93b4b618c32107a580cb6107322c02589c3a3072e2c4a9cdc09d018531f628b851318f91ea638e837a86774ecc35b84f70db21ea4383833b040247d219dc4f70db211d427284f70db21adc3d4870704f24e6c19d91e906e50cee19d8337250947a604082c88f5311d435b84f70db21ea4272939b09ee11d436c87a909ca1174218865923d14f0e0828132a783036c06c903aa77f05e41858374a76b026406453af81ce03747a94f9b807600fc01e8f9aa3d313dc23a86b708364eba3d4c2010f524ecc27b86b708ea1b648f453b388ea1adc27b86010bfe4ecc27b86b70db24ed438353bd8da20a1c48653bb88a23bea9dad3b50c024e6a9dcc17906414ede1928372a76b09e423a939709c939367738e4d0c523c0a9d9c27d0cd6118c9d7c5d1096947a68f493aea76314ac08f53af84021a6c05380cb01d6174425d51f581de47d448153ad867205529d5c0dd27531f4c45a8656a74f05cc1b953a58d5e1d1c3c353a38102032a9d0cb9d0e9e323a9cfc28705654e760448372a2f3115c8bc539b8ba216d447a5399842608aa9cbc0ef05912bd61d3839b074a2bd288bd11721ee0f7486653958d5e1e2a9c9c17102a94e4608e87f30ffd4e3e36e869aa71b20ec180538b8ea60eb4170879527131a2c1c8538784c6481a972c74725c94e161c6838f0e6a1a443d7535f8d524d7a9c1c7e30fed4e0616c839706f94dfe1fe8522a6fb11c4250537b8d5a1e2a9bcc10f02a14dde48b89090f4a1e8c338870f0f094dd63b583cb0f5d4dce1738740a27b1b4489e53718dba1db421a863ca6df11a4337460f84521d34307536d873e23aa9b5c6d10f494da63a38788a6cf1d4c3ca536585d209329b1c7550e814d8611482fea6a30f2c173876b26a21eba58dc6ad163515f628a857ca6bf1024308535d875646929adc3ab268d4d6623e869aa6af4aec1c853558d764d4e3aa861ca6931d243579348a6a31a441c981bb07154d3e04e8036a69b1ab4973534b82de053a58dc6af163521064208332a6930ea43c6534785c20e328cec6d323394d16145838ea687191c31f53418e8e321a99fc7d50fd94cf612190a298e3145c28a8c70a67705d40aa520184de09420d2c6470c3d068e0d281a30712480299cc2b907d54cde0be8372a66b0b8418e533382e2053a998c7f30fa14cbe1d6879aa65b066c098532b83364c9a994c399050a0dfa993c4790b421622992c2e10e81492692484eea64724444808784a6431a9c3a28784a63f029c069514f8a2a453a98ec3f9082d4c6635783a70f0d453e3a3858f112e453c2bd891126314c6e8a0857b263319ec3cf5317a1da14e47fa51d9a3b21e1a98ac89312114c4e1fa8436a6231b6c3b3845b261f11a431e530d8db61d9c322863d04e219ba985c20f0be94c262d48792a60f416482b84c51eb14c16138824aa60705e41b55301a40615ea97fc40b10b201ba97ec6b90ea21e4a97dc90309c9416e82d90570a723f7a20ac6bb082a18728eac40923a94be605280caa5ef043c97ac173029d4bce1d58390a5e309e41b552ef84ba1f52976c0a501a5470635491c0a3ab16348ea88d0a5d7244490188d0a5d3219420552e7a3861e32972c6af0f194b8e2d385f4a5c3168425a4897a406240444b52df8f7e1faa96ec3af07a14b6e09b87fd0f813f5e0528fd6a5b3029406652d78d5a1e1296ac6bd0b3e1e4a969c6ad0b224b148e18784a59b03c406852c78d7a16ac3c952c58a2e1644944c4710af549be139823ca4d309ec33452138a2a479e239857aa3ab14cc43688aaa39f043c0a751c1881218328dec6a70f1946ee13d866ca33b0a0c46b517987ea10ea8adc7bb0f81234623888d0a2ab0144966514580a24b1a89fc039251120de3bc8836a27b1dd48dd46738ee619ca487c77322b5240e02992c4912f1dcc44b48fd808a467247dc775228918ae3b0862a8b871df42e148f98da2473a47bc6d1237923d602c913c91e709e48bc45218f021482316c5f90c5923b63be91c091d71de48aa48e9809a49a2471c27924dd220601e888091c31dcc89f48dd8d8e4752469c77d242523463bb91e686ff1de41bf460d8bee183208ec03b023908b601e822c845f00f4117422b807a08aa206c03f0819102e01f840a881f00fc20740b7807202da05cc039017102ce01c80b2816b00e405a40bb807202ea09bc04d026d04d602681348277013409d4139809a04e2099c04d0265048601d81208193012c0644245809e0912091c03b0245104601f8410823f00ec08f442780a2109a214c0510851109602884248857014421547a38eea1e8a416c903105922ee48188ba8fb3243c3ec401991c60062434c8e310d12076471881c8fc7238c3f148b791c6234a3f7c8e30fdd222e471888a90eb238c43a487391ee2342433c8f710cd200647b88008feb23dc3fa486191ee21ca419c8611065224e45b889290ff22dc43f48d791d62372447c8eb11d120ee47c883a90db23e4447485990b221b246ac85911ad229642c88a4911b2164446487990b221e245ac8b511a9209e45a8826903f22d440f47bf91fa1efa459c8fd1165219647e88648f7723ec3dd482391f6208a392c8f50e491f6e47987248fb3) (q (ReplayFast.packedGroup 6 0x53b62ff8601190e32043248c84a4e304d49388568a9d72e4c5c794e98c922e5aa73c0d7240d539606f809301661f7e3ef8206a9c717fc300827d0cd602241ba54bf8bfe1814a5f54e18c1237daa6fc15d0269537643488029b5301440268da8a9b705cca6cc7310e761804301856109a610e2a6bc53116fd5356234866aa9a717fc302827704715346770852d1e09533e26c93d2a99b17fc301841aa99722d43e954c98c02180c2a3843aa5470d5c1f5528f8ec60ef49518243251d531e1968d8e948f010c52354c59c5e360c17d8e9c86fb2444427837ca9873a741f48e7aa983380c74c83e91ced52fe13a8238a473382c75083e91cfd46d6136824ca2ab13148aa4a478212027c8fb41998ea21e6a0cac199032a00da509c45d2471087e026821f1e9d261e8da8568862f111c1f9852d085215ac43a88a0843f01447bd821f130e1d546a78f7f1426117422b8f83062e3de2509c755009e3d8c0288f7b24aa3de491c8f83062f291c5098f5d0a5a0c5c7a4498780a23dec4c38d4f1efd261e8dc8f4900a23dec509852d1ef2115c8dc8f4900a23dec1fa8986a8931fec4528568a47309c491c525587ea106a8c4c8691141261e10f804f1ec651247b78a13130e14b417d8f791eba186c20d4f7782ea18ea6a7c1751237153c31dc45b0ae510be31d824e843f46247ac8171009e3d8c0288f7b00aa353c6a694bf043e18eca2f8153029e10bc0f28f7729824cdc7b783dd1ed6246c92a421f809e3d8c0288f7b1a9e353410f803300620444127855f011610ea10fc171009e3d8c0288f7b1a9e35340a9814f0abe079410f8f77049e5306136826f1ed60f747b754bfa3123d640b8804f1ec601447bd8d4f1a9a0d141a48343067a46cc2af81e702a146260278f6300a23dec6a78d4d297e157c8c4863b28be1d041fe852329820d1419e8f7707be3dbaa60c0511ef63534a5f8d4f009e3d8c31d945f0abe16cc0ab455f8aae157c3a054bf809e3d8ca5f8343043e53049d38f6ea9830fa48d78f6aa97f09b41378f6b07d23dbaa5ec80d0fe604728c4c04f1ec601447bd8d4f1a9a45e47bc918922ea467c7ae86231f06291e3048a46a31346241a2834906860cf48d9874102a20ff49fdc5bd087d46260448087087646241fe834927f552ee137824ea973468c9fd814ea37305bc8dc54b7842e08d2a5ac2e70ede0d3aa59c2ed05120e2a982c645260a18f2a58c62504ee1872a57c0f501fa12e2a56c0ed25f152ae37c86f10d3552a613e817d06e9529e3af91e0a94b09d411e54a3806208e29b3c6b5075a4d9aa50c5810f96245c967534da58a16449a6470da3b21e7a385c70d0d0a1c2aa4fc6b70a0a1c0a315c5f90c5552760b881508b0b1cfc2c185850a3e0e4a8e1c7852386479aa4dd31923da47e23ecc2d70eca1f62a4cc0310495525e0b98154a92b241c44786e4a927161409851918c024642306c4030c194dce3c09372a923192436091f8a91f09cc164548d85ca469c190548ba3c219f41bd5489858a0a72a43c2e7071547e635291f8a90b1b3c9e754838cb21b54381548189220a7aa3fd20d10551f6e46b87daa8fb49f4456547b84ee08f2a3cc463083d51de361947587764f3a941d28307d551ce3be876b28e30b7c3a0546f850a0deaa36c76f0e81090627a8240917722ec473546b85ca049c18e546985c60c6aa33c749073e1e1aa32d1eb0f3d518e0a883cf02a55186a0a8416a71f0bec1155195887610dc8ca938ea8bf044c0888740a8bb037405a87e110c21314212545b81da51660f180caa88f511c3e0545782ea153c0a854558a5a040409054538d0a1a3c25c44bf897e1a2425b545181ce49e4276544f85da0a241c8544d88860fcc08f94250815512e4078206a89305cc137833d06e1463e20d84170d76463aa23c7fd0265511601c80e30f81184e30984ab0831510e319854d0875510606f8039009a04043eb543f8d161a6425d543d861e04aaa1dc4690cd650ec3124227844e103aa1dc66d28731acc33554378bc6178438454358eaa1892a19c06d00d213142128139286321e4402542f8a5a0fcc2054ba987820ee41de8ba8a85b102c42c87e6a857022c9ce542988ba10f2a13c6850d1e12eaa12c8590ff51ef604c87bca3df1a848f7542388921f52a10c08b05a1507e3508749074a1e1a1a9c7530f350d2e1a98735069550760b381010a7204daa0dc0290119506617582e506e1505e17182e906e14e6e075939aa82b13d421b5413822a1d02a08c0f1281f135c067540d8202047aa05c21b0471502613b8031234e0c5ca03c6170471501630c866ea7ff019c036844127fd500e035806700da08ac40f87f90fca047400780b2a7eb01ac0338011002a4fd2a00c32504894ffe20d84170c0e1224116881b0fc202ea9fec341066a1d029fdc3430e814fe611693f7903e1f929fac0b327e74e0c08f53f18c32106a9f7c4a9082d4fb6081811e814f029c06753eb89a6156c21b53e98ffe1fcc08f53e7801e02d29f2c10127c7047c3f887fd11d14f8611793df848a208c40b53dd903e1fe29edc32d042609123f5c0910fd54f669c180b4a7ab0bec08e87f70fc6207405a8011045d1fae06493d50fd54f5e30a841aa7ab496c05a53d3813a03ac06647a1a28245a43d0485d90ba216c42791410f414f4639e873106a14f3e3bc93cd11ae) (ReplayFast.packedGroup 6 0x95c131908b217a0cfc11386372bc6146c50995c5291a56760c0959ca91b398472e95dd20ce095c845833f05d600ac018801d004a00cc13190bd044e18dcaf1851b0e82284c30a90b32b8a03fc9d38fe9064a01a429b95e1026d089e85a95dd20ce095c845833f04c642f41758325274e3fa4036806904aa03fc0158025003a00c40198e5d1cc2089c0c084692ba614dc28d81370e82200c9eb887521660fcc21486270cd65714ace4227a16a42e407f93a71fd20c940348539026e1ffc43287f324b65774833825721160cfc13190bd05d65234aeb90b307e65794036806928aa14b411355d780ca00cc72e8e6108c6106c20b86150912469c3a08fa1022e4064aeb852b217657ae25895b71e515236aee906704ae422c19f8263217a4e9c7f480690066397473082f1291a1d541898fa128aa42ccaf3c4630835577619293a71fd201a407f80332bba1dbc19f87712116097485e95d32172578c85a8539026e1ffc3f988652bce0bc41878fa128aa57a69f890b2abcf01b412a80310472181c30c90b307e6103c29695e59f4205e4ace55e388ba10eaaf0d5e1217157767308e5d05d657743a0825506060c949d38fe900d203fc8e290b9026600c412a82390c3642ccaf0c7ff0fe601a407f95e11f4214b408f55e184aa05e41ba55dd864a4e9c7f4806904aa03fc018810d1f4204cc3ff87f32bba08d2aefc4610ae55776178811cabb700c411a55d7a74e3fa407f9520aba70604ae8c4690ae54e9e12a8e5d1cc24e9cae890a9067a0d04845825d04ae42f4ae69066aba34e9cae88e5d1cc2096c13082692116419c85e83492ba54e9e12a95d7215205cc9d3836aabb3009400e845f24a1575e12a803104b65756125908aaba7558ca2f55d184aa041c9d383190062044418e8755046d573e1ef9038a74f4e9c85e95cf04aa397473095d1067a1dbc84595cd04ae419aae8c17304aa0dca9d3c25504ba09a484590a9067a4e9aae7c2550062573c85e825d04d2422ca8990a8ab9f0bc40838fa100da01a4032825501fe397473095cf28be1d54335845d08ce11a423190b5216e42e4859852d02421fdc434942f0926125c85d8f29038a550c81c55cf820e044412a8727063a05cc1a08372ab9b044c018945f0606501aae5c24f2115572629695c7882e42caae2c2df26c5570e1fa8457082d56e60e095b9217557060718497016956fe2ef90beab7b038caddc499016956e60de81a91e52406407184992b6f024c05a55a382c6568aadac15d24be04d2ad9c27d011954860ad93e92a4156c6137836aab5f07749bc55ad88c20232ad5c09101ae0322ad4c255064a0d7485495a783020dcaad2c45b086d568e0809542ab43124c205559f8bda42faacdc2772309250692d88652b3524fe4a0893f0119567613e8374ab37126c20580130169566612d825721520c3c833542380a2508aacbc01d004a0232188c01b00460232181c31106061d02abbc1f32aed231624d80b48c5f23bc462862eab2b11942698547086d564e2588416ab2301441f992feab1f09f4335558d82560c141898740a82b1b7431f454d87ea105c2a69414ab17098401e816901ce4512051c16327d9028605080a30d3555de2a59576ab13186420c558781ce03747aa53f188c64fc2a5bc26b296d561626280c8ab070d148d755818106022c061957f805e105a3ebc03b0fad55f601d816708a21f5aabdc3f30c52109aabcc1f525f155de0ba9378aaeb0104079808c89b7134426d869aaae721944385571872e0ee447543cf879e092aab7c3bb050a1e828a4c75f077e0d648a491e0aadb040c298944caad707cc9bc55698a7204d2252c0f7094a028c06140b981724fdc9cc42a182060bec08e40b7852602da14dc29b0cee0a82ab3c45d0c6e4ac2a02c463280955962959261840e49842b455638c2e0c8aab0c1750a960542aafc04f089218a43e988270489557601a8238a70f00f40b0804d08aa4e1aaadc15d020a497c09955598206059caabc52b2aab512408f55538aaa044c0a85551821e46a2aa7c4e3086d553612b8213045d552e13e82750c3d552627192d8a7cb056c9f25547810202142b955458d6e12f2aa1c2072356047aaa0c45709c64c4a8b5c0fd22d554fe01f844d240d54f622f93eeaa7754cc1ef8ea4aa7314e46da553787c20f6c72e5535aa6a39741f48e86aa6b0f941f38e58aa670f941ed8e88aa6302948fb4d6d80aa015c9e84d699ada385c74382fd1ad154be06c8d42aa5b1b8c6fe552b9ab6059c70055298b521e6aa93c49701c602eaa92c2f902ca0472a91c15b2a430404099551f8e621cf41aa92a7029202baa8ec60129da10246208c3f8c9230faa8dc5ff171d5406a808edd08963bea945d505251638baa8cc2fd2731545e37e8664aa2b05ac0b18d7caa270cf412755118fee047aa87c0eb013a032aa86c0df2a17024c05953c78bfe18149e3550981d2036c6a154e9a9d22e4aa83c2fd16fd35b6a838d6d05ee357aa83c2f905f6386a9dcc36d27720dcaa82c26304ba383aa81c03f007a3872a80c453089e3b42927c213249d53fe06f80e71a1153f63f98122a9f703bc16854f9861e52faa7bc04f009634aaa7ac09d019d394ea7a8e7b04b2394aa7ac26704ba38daa64c45b299153ce6ba85391aa50e0646b8853070153c6041808106e953be044808b06e9)))) (q (q (ReplayFast.packedGroup 6 0xbd404980972032045c08a87410eb21f6c27986c509d94e9e02693a71fd1152609f90671f4200cc23493ef217614c485993d70836105c303848908d204fc8338fa1044e03fc72e8e612bba3fa40ad854902fe060481c90a901be4f522a4cfa11cc2397423495dd1fd2056c244813f20ce00ac012801d0062565c2b980d50a3615243a0811528324064854809327b20a82aeec1752b8b517caccc5510ae54fbe23493ef1fd205d427e53ef82b600ec07f85e52072037c9f7811d05e20becace90a8a7df0134234822701fe00cc3f887f70ffa481cacc95db216a110c22290b327de42daaccc5e5207215cc29b94de880b11a4acc43178a5a572425890b2827f3e8409f9039062e00cc9f890b30a5a14c485c835d8bca42ea18bcfa1062e3fa4ae293a7027e40e40b88405044e03fc012801d06ba1f5c85980d5011a461423390b5216e513407195d589263ca4ae6c1c52175571672e8e6102ce059485c90a92b9a503e2a895d2a74f00c40198051009e503c85a908b0296117431b843aa32f01443eb413f806657a47d083171fd2058c202822701fe00ac012801d00624e9c8cb90b708ce02340ba813d027e42e4296940f0fae03640658f64a81f014402790b5297a422a8cbc3171fd23e849b190b902ea11a48cb536381ce058c07f9362a74f3e840b180ff010a020406a919721724d8e2969542a32f0c5c7f484fd8a9615ca202c3171fd200cc22093a7216a0d74859844d089642e485b81750a9e565c27e8436862f3e8407f802b062e42d422e835d2166465c226844b217242dc8cd9039080a503c0ad844d2172007407f8033089642dc22e919b207210148c295db10061fbca2180670062397473095c509824ed480c8117022a08d49b18236ab8b00748c2845d00665712202c44b216e019c0ad80f101ee3d947948091080a50264068206880b019c92d87f3016a101408f519b82fe03ecacb5197862e42d422e8fa102b600ec0188033232e510caea8081281208d411b82e5233550260158025003a00c472e8e612812574c192851b06060dc2aeac15b009a00ec113801d00664614aed88032baa481aaedc17f20720604aebc0ff025a537c0998537064a467c95c55d582fe40e422e80e701b242dc7b284d72b8b15c421b5197a172465caed540fa81e3d92a2ac0812aea03ec7948497216d465e8cb86170c0e3e8418b90b506ba42cc296815b009a00ec113802b003a0bc41729455063a1fdc4349207082203542449185018605f479480df2071465e18b90b506ba42cc22e8fa102b60134096803b044e03fc018823905e20b94a2a87f10fee1ff490395c5232e18dc95c8132ab8b007406a9185006208e422e80331cba39840be90390cd6039c06c8633216e3d9418184d70a3a10da18bcfa100664e9c18b90b92b8a57a2ae7c0e3216d57160ad80ff00620fcc29695a928aa0bc411c8607081e512443155a981fe1fc4a24c7fd2ad10c5e9d383171f4211a41ae90b3289250ce192812d004a007401880d528660232a24c3f3064a056c026812d0076089c01887c110de5124ad4824f06e64ae2ad4c4690c4e10a4a6ec5370ae55126192812d2867060412592b8a74f110c1ae90b2862f3e840ad804d0076089c18b90b908d20d7485983f3286601bc42c93a70c0e103c29885cd217550ce012801d01aa02340bf903901ce175485b540988d2013411380ff0302565cae980d50a6e4b6a9d3c031046d10be2eb870886bb00cc9f843478ede19aa18bc031006657a4a0e87ff0fe6056c1ae94550c0e0bc411c42278062095403693a71fd2089c854826104d2419c85e831708ba11a423190b5217242cc1a38fa128920bc41ad82390c0e0d721a3d3a71fd2089c8548269217a0c5c22e90b508d242e429c846321660fcc23390b7010a0984833825b211601b4034825501fe00ac0188e5d1cc2502431a824f064a0d1c09b90b1100650cc43a8f65084a130406681eb2b9d0c5e11390a904d242f4130906704b6422c12a8e5d1cc20c5c08694090e4e10baa36c025003a03ac092808c862f089c854825b21160954018831704990d7629683f3283a537420743178066089c854826120ce09a485e93f121663e8412d908b274e3fa403486270c6e42d41ae90b90a720c5a1aec033044e42a4130906704d242f49f890b304b6422c31b90b507e600c412a946d0c6a189ca0393a71fd2019472e8e612b8a15cc0bf90392b521d0408b901906ba556aad4d3a71fd2019408a90192b52556aae2d3a71fd201b403480ff0a6e10a443c8805026956660bf9574a8db089c854826120ce096c845825505ca23f2217c03104960934175946c867f18643354227844e4e9c7f4825500660cfc85a95c505e20b9421795991f42575c19093f12ba9575eacc8fa1085e5714178833f216a089c9d38fe904aa00cc3aa95e72bab42cca2495a72171566621795c505ca089c12a80311cba398408683132b321d048458635049d512629c806d00d251542969448a31346242b455c5844e0db2a5ec637049d10be1138255006242f412e95d4867f089c034806504aa03fc19f842f1f424cdc1b6903905e25236a5e8206885f089c12a80311cba39840bc91a706e25664217908a867f089c1b6872d0e4e397473083030eaa419c12b82632116284c85e42278056009400e80310066397473095dd20ce) (ReplayFast.packedGroup 6 0x1496450856c864f013401d822701fe00cc29b8539216a115c21b93d90982134c3ea87d7216e2224ae4848909d907a609f90bd0fb642e422a814b1f4203fc0f48f29038a555c85d41e983d242d422b8fe9009a04fc85e87db217211540a58fa10076089c07f8033064e42a40be959701aa03b43e887d71eca496ca174327a16a115c22a803b044e03fc0198e5f1cb6555429785252b92106c30383270a5642dc197c4a921750c9e02680e3288a1f4c3fe88b5026e194c32b8327065a0cbc360862e83d33fa4026813f217a1f6c85c845502963e8411380ff006607a4a0e87ff0ffa1fcc08f852b217607147949445216e117c25495c883d33e8409f90bd02961f6c85c8fe9009a115401d822700620c94a1992c11e5207a47b29455216e131406e842b28bb21e403754558066510622f93d5895a105a0f4c031027e42f419294331fd21f6c85c845502963e8407f944121164ae49ea833121620dac0f482f127a6047426087f110de10aaa20c32529314b06018832504960c947f4804d027e42f43ed90b908aa052c7d0803b044e03fc95c93d52bb20dac85b82f101c64b02a19c6270c52572aa17d5c90122503e24480b4a7df181c304823920cd4f6621b84d32a9e42dc06e8f648fb704fc85e959f216e114c2ec903901ce1f6c85a845b02963e8401d822700664fbc21b84c1281e3fa408781752032565c9ec8f6500964cfc9da540f8076089c07393a6a7df039c2a793a71fd14f66075903901ce3e8401d8227274e3fa408781d0a74f01348cdd2071237204410347db829604fc85e8fa10076089c3ed90b708ca466c7f481752b2e0354a11880f1235466e7d087db216e11940a580ff004a0074018919b01aa50cc046813303021ffc85487f3023a0bc417d823520cd466e7d0813f217a1124028814b0076089c8cd47db827e42f42ec903902963e8401d822701ce508c40785d92072039c3ed519b8f821ff407f8133064a0144113813f217a11240a58fa10076481c3fb80ff023a0bc41ac92a92151246e2ec90390fb7052c103435d8912105a17ac7ed2769052e7d0815900d6058c0ad816702ca40e47f490b92152043c80c82f51e52024c0a590b3123642d41f9835d216e1016232919a829700cc72e8e6108c25664a2f841b0ae61d540a5837086bb125cae087e110ce102c298835c85eb3e840ad8fe902ca42a40b390b902c640e40358159027e42f40158025006203ccaba845b08c2119485a90b3216e0fcc0a082f5080a21c4432840b0a625732202c3f32af6109c84586272a250bd624995cc828313042628f6503fa033209fcfa1004a04fc0a0816302ce40e420290b8828304fc9d38fa10076089c012801d028242e4234840520720bd4046857301aa03ac07b85371eca42dc92f88e91fd2043c2a79019216a0264222933f2b091526405820685eb009420281810bae4ada0a0c13f274e3e8411380ff003a00cc0a0811f0fe21fdc41188690a921f6c24482f521661134a9f942f0822102c85a8607002e11748c28a130cd6422c313824527aa40e406c80e71eca42dc26b94f4a7ab05c40be92b88fb704fc7d093a7006605042a486338056030a2a4c22701fe035407b957d216d0bd607f80330282047c3fd88a5274e089c01284ad216e55f422880dd01aa039c7b28569025e40e429b81711fd20a6629c954121690506296852b216642ec2319592827f3e849d38f29053204fc2a490b902ce1f6c07f811f0fee089c019863302820bd43eb957d2a7e111c85b90b3216a185421b866f09ee106217ad5972172059c06f80e301ae40e485b82f51ec91f6e11380ff0882119cae787d6828314dc794829901fe3e8409f85492172059c08f87f10ffa18ccacb8141026a3fa2319c0ff02ce047c3fb93a7044e00cc06a957d2a7e42dc85986150cde142420c4549a74e089c07f8025003a00cc23493d7216615247f4815b023e1fc43fe8633011a15cc06a85370fae112c85b919b29be40e2319c15b044e05fcaed9039216a110ca20454988d24e9c11380ff004a00740ba808d01aa15243eb84431a9e42d22a4c10f2032024c00e8469004a05d4046806b02c6059481c90a92336515407695d3216e3d9429b854f216a0fcca2e413f9f423974730813f02b6059c0b28fe9217242a4a07945e827f3ca414c8fa101fe009400e811f027e035406f80e301ae40e485b8f6508ce466c04690b905eb05c42a482f521691526ad48fe885eb00ac26b81eb019904fe794829901fe3e849d3813f20ce089c01987d708820bd42448549089a571a2a4cfa1027e419c794829905ea12249d380ff044e1f5c220811f0fe21ff401990b92b8e110407f80331cba3984221844b216a42dca21919b28be40e47f495d729be14dcae94407891211043038407083242ca17ad3a701fe089c3eb8441023e1fdc40e87e30056009400e80331cba398405a80110126024480c8f65021e045c08a8fe90e820bd485c9443216a513422290b3216e466c0789039011a060485482fb07be08bc858860703ea19bc20c84f701990bd607f82270fae110408f80332afa56a485b90b509ae18cc21c4299a74e04fc8338fa10076089c07f80331cbe396c72e8e610a9242e40b3852d0a5e14ac29290b32176118c20d84170c2a122425490b701c6114490387d10faa44fc3fb925b11120a64147811d016a)) (q (ReplayFast.packedGroup 6 0x9ac8589067063207e417d8a9a827b043429c90b5006600140458537086e134c85b84512a9e3d94260852f009a04b411380ff276a1fb440087d5026600f4833827504d64ae2086c13d021a4b0214cc005011600cc296852b2b920cbc85941e981ae02d209ec10d207242dc360813c827f1aec30f413d827a3e8408687db207104f601d804d000a089c019813d103a04fc09292072166114c85e827104ee09f484590672152084c17d822f0c0e579a09fc0dd1eca043481c81eb000a020c01580ca827b200c474410d821a3d9409e90b709b20014041802b019d04f607f80e72b69049601f844b240d043606c80ff2b6900160f49039027a001485c817b024a04347b281071fd203fca6e80d92b69001609281e9207204347b2813d020e3fa40849019000a04fc85a414b898210da09fc0d902ba03fc01982072b6a202c29b87e9086e042e26093b4800b07a481c810d1eca036400290b7027a041c7f4815d009a089c07f9569088e200c903953f007242cc79480f7021504960f49039021a3d9406c8005216e04f40838fe902ba013411380ff08b2119422f90b5217242ccab4953f1005043600290b7027a03c408590b3024a42e4226810d1e52052c3ff8865053242d41f9946d08ce072c85e90bb0a5204fa14cc45928d9052e09e8005216e03c409290b9020e3fa40f4903902ba03fc01981352ad214dc31790b4821b04f40838fe903d240e40ae80df021a081a092c025003a05ec232808c821b042c859803f027a041c7f481e9207205740268227101e20443ea953f088242e40bd95968217001485b813d08be0494acb400583d240e409e81071fd20434085822701fe00cc073840527de3ca48cb803f21660014075814b217256d429b82988297009400e817b2b5900168cb8005283a42f4019813d0216043420281e92072039c0838fe902ba042480c80ff00623d949b190b5285e13143f688611002109c0a58132a6c7465c01f90b30066115c20b9197007e42cc22b80ff027a041c7f481e9207200cc085810d080a039c0ae848928a24d8cada544988b602328cbc227027a041c7f481e9207200cc085810d080a465aa19c0e7233550be04c9584a83b00cc09e810b021a10140f4903901ce041c7f4815d009a089c07f942f0f821ff4a0e8135216a14dcab490b902f65742a17c033007e00f485993f120cd507622e80ff044e04f40849019020e3fa40f490390066042c086840527de3ca4073815d004a00c43f487fd026604d41928537297a10dc95c84c123424ed40758f64880b11042298445217a101485a53ef8072465e073815d274d101672e8e610896114485993ef217107a609e810d021600940198e5d1cc205dc0f490b7080a565caba8f29232e114c2258451088a42f485990b9216a4fbe9eb94430e81465e01c9196a6c7130429b8436a32f041c7f480d5009a089cadc87e10faa1b060b085d9217110160f490b7027a00c42208405217211a422d8461217a42d485983f3024e07040de95b921763ca43f0849910ce4fbc2064405888207a485b813d020e3fa402682270066058420290b508ae42cc01f91970a6e14bc36087d0a32f041c7f481610fb703fc09a87ff0d83496cadc4405827a041c7f4816103d242dc07f94490fba56e20f4c13d02ee041c7f48025003a101407d95d92172023485981610882119c22c90bd216a14e41f981e910c604fc29481c1217507a609e81071fd203fc018886f0ffa10a409b814b864a50ca09fc13d0062103c303860920ce049c11c413d844e03fc012801d1f4204fc85e814b0fb642e422a81e90d8204f40b89363216e03ecaec808d21661164296919721694d8e0f4813d02e21f6c85c8fa126c614b4859941d00a2012c85a8f6508ae03b4acb541d9f4207a40879019027a1f6c85c93630d8204fc85e8455029600ec11380330fa2496ca0e808501e6572479484892b6d50767d0802b03d2043c80c813d0fb642e49b1852d216614ac85d814b027e42f422a82270d8200ec3e087e902e2009400e808d038a115c79490b501265614a2c8f64a6c707a409e81710d8204fc85e87db217211540a58fa1044e03fc012801d0fae047c028804b000e00343fb90b51eca1f8c43480ed011a115c85995c12baa102a09ec6c103d204fc85e87db2172052c7d09039027a42dca0e93632165507607f95430076089ca0e8457216a508ca25541d8a5642ec08790190066572418b84891e52024c9f1c7df016904f60f4810f03a23e840f486c1027e42f43ed90b908aa052c11380ff0056009400e80f728aa42cc29687d700a2012c85a8f6508b2135c046813d01994f6607380d901be42dc7b28e5f1e511b0636090b701ce56fc81c46c1805607a43608f291cbe3d9406c92c18bba40e272fc1fd299d1b0606a80df01ae40e47b281e309b2033232bc52d0a5642cc85d84572b860c5c25495cf1e5118be22c84d7086d07a609f90bd0fb642e422a814b1f42089c07f80331fd201340f490b30a5a1f5c9f185370a7242d4297d3d908b242dc07380e301ba40e47948f65064f138c0f593d283d33fa409f90bd0fb642e422a814b1f4203fc19381e920724f8c22a862f064e0134297462f864e013401d822701fe117c85b80e70f82481c3fe87f7026e04741ac82f129de42a2297c52b2176115401d822700660c5c79480df240e) (q (ReplayFast.packedGroup 6 0xa4c9fa93fe8c63088408d91791e36005c10d8fe307ea016402384411b42367c26a86310c261a6c05580370422570c25491bb1fd20a4ca0182fb1fda4f6413e812f02fa076a8ddc0fd04f61bfc1665179802e128cae1463188820fd400b84d504423c6c0238da11b3e00c4ae1848922f2128c255869a89ab18c426a8438a2f3016403593630fee1f8c0f48f4b01e2135c05344b78dfe46ea110c017017b12b4ae14017ab86005c25983f508823fec2288ffd08a640049eb9443043601640238da11b3e495405e8f8902f6469c09580c1017e04bc01b954b28d102f67fd84511ffa02f47ed85f1200502f622092551ff611447fe83f5002e12cc253845320024f5ca21821b1fc601640238da11b3e12dc2a1874104420bec7f6954b0302505ca0c9185017a00da110c6071ff6114c800806b00da08848bc954d045e3f941089211049945e603580670cb72064a04422180b236846cf86370c623f94050869b2a9a088440e80370fee03fc08e44b788824954229900108a23ff4ae991792a8e3fb432c865b07d20b447f440179ff611447fe80170bc6400a00bc3f508823fec2288ffd08a640049eb944304363f8c02c80471b42367ca13943f080e495425b801708f64ac4ab385430cb63f943a0821327aa05ec8d3812b27df0b8c01b53d588a23ff42208f1b04363f8c1fa8059008e4ffc1498fe924ae076a10dc3f504363fec22993f12001086e9ea83f500b2011c2208da11b3e570c254925527e2186c80084551ffa15349f793130a861d0410d940d006e469c09e81d8a81b400422a8ffd09123c6c0358067011e02d42f7925b28123f6a9f7d5c309124f5478d80670982135c3f58f4aa7b303ec0ed53d587ea110420b93f1095a40042298ffaa6c74fb408f8fd501fe4c960558036a58300d411b52b987ea54f2928c6d908ea1adc34d519782e249428c7c44b0a52124c8c4d189081542f63b49096a1731e0499250a98b560d4a845c197032647da80cc0ef12053ca6237849c9cc30b1498c8d4fa3da1ba2637c2c10dcd21c622c8438896f12dc20b48618d8e0aca38bc7190e2e1a0a424c3c926b5066635c81988caf1a2c3cd452f92321e92270c7490e1912dea1f918e880f12dc25d86bb24a9101607692d8862f1b5431e42998452419a113c1012a41052e0ad940c822b468caa987408227156c0a8410d82e60ce40a74017a6260fd48c74005800a022c04380170a6e138400b8537022a04347f481071f4200ec0879019000a022c11380330226101414c95c90a5642dc24490bb062e3ca407195b70fc21f9c3ea888d00a213b40a590b48227111c08990b4880b04540868fe9020e3e8407f811f0ff622942b74121a4b656da00bc017216a044c08a810d1fd2041c7d0803b021e4064002808b044e03fc01981212172101c859840504d6422c02795550cae572429587d1091242ec92d95ea880b101c85981212172005c85a8113022a04347f481071f4200ec0879019000a022c113803320ce101432b95c90a56122485d84b11e5256dc3f087f50faa0a8402790a904de422a202c1212172005c85a8113022a04347f48107080a3e82215c6b30c3d101e0868fe9024242e40838fa10a5a005c85a8113022a101607f9554828318246374121802e050485a4113821a3fa40888113000a022c0198405216e048485e8455089e42e4859854f28c10486019810d1fd2044c0888405216e019c08a81071f42043c80c8005010603fc015827104ee09f4845906721520bec0a090b9053204843fb87e3103a553420395b7089a3ca43ed90b2828304346a78fe8802f04347f48005010e022c0198e5d1cc2005c2238443089242e485990bd27ae571200bc10d1fd2041c7d0803b044e014408a8005002e422c135906704de42a4087901905421fdc903808300564f6481c842b0282177485b442b821a3fa40838fa10076089c02881150fee481c9ec903903ce1fe442487f110de001400b908b04de42a4135906705f6021c041802b084a0fcc859886106ca3d9419280cd0b6a055200bc051000a020c01580171eca032c08a810d1fd2041c7d0803b044e078c81c842b233640e407390b70bce42fa215c10d1fd2043c08381d4802f04347f48005010600ac00b8141216e04347f48051022a041c7d0803b044e177481c80d92335005e0868fe900a204540838fa10076089c07f842b002e1094438886f0fe61f0406c80dd207242dc08f82990bde42e2215c051022a04347f481071f4200ec0879019000a089c297842b084a18a41f990bd216609dc13e90672152218490387f70541218600280830056037406b90b71e521f6e25680c28a5f04347f4810f203202640288115020e3e8401d80050116089c07f803310e221bc3df87c107e6037406b90b3216e4f547944115821a3fa40838fa1000a021c045816709fa42e2086c005010e022c0868537022a05842704115821a00140458537010e0454270c57321710cbe21b9415087504f608b9412822b043429b804d000a022c11380ff006614e485a843709c210ec29784d3216e114409e9019022a04247d0803b240e200c099832f064a09bc13a827d0c7e1c9c190836c8d8312640f4c09103d10cbe854810d0a7242d40198005011614dc21b84d3216e1144113804d0a5e04f480c81091f4200ec9038803025a03fc09992b90656) (ReplayFast.packedGroup 6 0x1454238857e917722ec37355f1a8fa1842ae2d5c50f7157a634784b49187230c4199564ab8b571416595e8abdf09e41b955e9abd2063c57755ed996a163462455e9875e16a4af495ed16a60e8c5ce55ed875e513c11d8b532bda2e6465f8229169e419aaf6c2c520ce2e741148cc2abd7487c54755e985c21d4c32bc6570721578636386e6ab8b5784ae287b8a96352c4ada841687ef0fdc20b55e587b20e32af1c06f111a13b230fc6e7053a191c112861e969f0ae41608b4eabc30ebc3dc55dd973a0d645e855db82f604aa219c059086600da14cc3a305314c3e2b9863b261d575e34f87ceabab16fc57655cf8d3e1924a4888bb0c1d573627384bea5f71a4434a869925f5572e0ba815087ff0ffc29155c9877a2f42ae3c3af2b8b16a40cc55bf877a2aa2adcc66d0c3d56d6a58808b08c608d430f559fab3e2bb2ad6c6a5053d56a63bb851511dd454630f91510c49567e2df87b8ab330dcc18f5595831e564a5e9c3bd17a552c631294b10469564e17383c9072556463ae8c72a94f0efca535301a3e6145c9808910a6a716949a94bb982e605425d0cba107760edc5dc4ba197de0efc5d0558d8c8e1b9aac4c10702a1068e23c86b7034556163af8bb698df1b1c637557b808a01f4021807b06e60c628b7d3b90635141e283916eaaeb049c0ea556f8e8a3232ab4c6b511a61c9c3ca43818ef20e02aafc3970d3e557c426946eaacf1b0c1d182c5229155961d182b905064aba91dc39b050e4a7c91f923aaabf08a41429488aaaf0e6c3c388ff22d20eec3af923b0cfa4762aaac45d086d1f3e16087ceaa971674996554985ce0e42a3fd47f053d550e1d482830576456495794679066242a8ecd1d923c1499e2859266a6db519c91f936ca8df0b641ce946ea6af1e049ab41a38f02068aa09c77528254c8e3509322a8071a84a014ff7808e3fda2a6c1630a9946262269188aa7b05acab2553b8886564205cc2570171548612e955eaa3305e4ac6551382c6550aa30c45928c149de0b59276a5771e0495d52bf80b24afa42bc75f10ad3d2e22a8f4a9cc31a847304c6f8d4231baa7ac3992add524e08295b49283037c4a0543b82ba081a9e6c27d2875160e2c194928cf319e49e651d58e96475247ec26b11f9529e36194a68437115410d4f1b82ca3c6a00bc45f002d465e02a919685430594150542f81ba50ba05bc0e1016d52f60b09568a90f095ca8c548386ae54eaa36c163023d1fae06b87eaa71f09849c748978b1e225a41fc175107d0cfe13b833ea5b3136496c500188ba40027fcc2771ff1184e233861289ab117426a44b788ce12da854c3b12151501e13b9406a80b09dca0252a984fa4aa2a34c4632b11515613894bca733095c9cc544383ee5522a1ec179287918ae365862aa83b1acca4153eb88b24faaa0dc273046d4f0606e93c0a75f03a49d753ad82e64eb258dc6a1163518b63ad862c91d3056c47448d38dae234a476c76b11d9087e025821ea4ab115c92a541981d653d2a0bc46129994c4e22b9312899b116426652d1842e4b428d8c45723614666022919890af0f0c42b91cca82717e48a59216a5070e5c1609282a81b0f2ca435323a646529a9f7c2e527dd50268ff887b03260e42a01d1d9294d4ffe0b39554a5070ee49419570a7eb490c4858788882b198420a53d98ce219dc9e553d78ede191246cc27911b1106620c802f01854f561398234907f15440a9433391de20fc19953b188a203a43e0536388ca15ca9a9c6bd0f354c9622c84d308790cfe231833ea61b07bc97c52d983fa4b32961c08b0112092c0188152a56308d49a98236a2f3022c04282c8a2d7084c11640a781de033c05392c2a00318dc21c4fff81e213647fec1f725b12d862318b609ff3186411c4ff78a0a1434a0d84169fab040c0b393b09e9709a40b687d4843705b42b7400d807e219c3ea800d0815000e07792f8800300040018188801f003c7fb844d1ffa112c10d8ffa9e370bec0914631a4b607a22a6c5312a85150e9868664801f003c7fc84451ff6111c7fe821b8bda400a00bc04701ee12b404680290831003e22083f5002e003c20b84ad09523c6c7ff821b1faa150c7c4852b1ffa1224035806709ea141c2f78fdb040e203492d80b503d2023c0678f4a84371104033801707ea105c2568f1b0126122405a87dd0fd218c48d8818504363f8c8b58ffd08aa1534800516b87ea105c25484ad0bde075a007c01707ea003c80084552b2a3ff26d0c0f1019d1f6e07b87da801f005c00780bd1e35003e2208017001e3f5410d8fe300ce024cae18489016a1f743f486312362153631b8fe504261532318c4c109ae03247a5422184f645aa007c2211e36003c7c485432b8502b605680ab0d35150e22083f5002e367c6d0821b0a863ff422a90010c2613540848fe300b2011c251869b015600dc108854da3763fa414983f504364ffc7f1454382120fd402c804702f6105c92a854d28c204ac25184ab0a861d5430f874109aa0b8c992869a801f088478d8631200211547fe9179002e086c7f18059008e01ac0338441001e3f6c0bf95c309124ac43f087f502460bec7f688e323163fa47f282a91e9602940ef80caa56307a405a8f4b011e135c0ef80cc801f088478d806b00ce550c103800f101a496c05a92118912570a8bcc3f5002e086c7f180fd1fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x63c424567188c65332b20c18b023158e613682c8a6b7066c9ad5421810a5082b18c6bd0b560ebc3cc56278336147ab0cc76b0f5d57e6b2d88eeabd71adc27b9606a1b30e9c86c55e1abea48d2ae4c4f708ea12e2acfc45f083d4966080815b2c4d10ce2199304a3ab0404b134f298db618f277bc2c12bc13ba6230841e91bf237c7944d4785821b1c374477f808e011431246f7879a59aa1b1c64726e10c0628a91d4814f0d8c3a396310f6a0c0405385050b321adc23c84bb01622d4c377c3a71075029e18096310f6a0d8c62480a718120e6c3a386ad0b261e1447f9169120e1dcc1dc82872cb616bc92c8c6c814f0d8cb1887b506022d4c1d3874718921ab42c98785120e29c453a877f0ee616740cd954b130616bc1d58b9d189231b4237883105720a0c8ce9565053a39d466182250dee1bbc37e8701014e188477b8d472b86131477452a780e200da92cc6d32c81413e28286b716871664422c479097520ee357931905720a0cb0c8906860358c43da8cb52c62567c1b18b4307360ddc3da87470f06163c3c4890511fe20ec8b48aef2c4606142d3820b108a2e7416c83b316a6413c0ea946f07be046c180484585e258c43da836316861d1c1cd858f0f1223fc8b48b530d5e4a4442251078ede0d32422c28512161f34483883107360ee415c87a7108a0faa87fc77124b12d0eb1887b5168632d286cc3bd26712d0e5a196310f6a30225a1cb432b3d409e39882e70792564c0cf92a7033a47da7b8c7712575157e02c851b0abe04625a1c3630b1e58c43da8747168659343c488ff114e2bbc2de906118d92d0e5a185a70a2a0d8c2c796310d6e141424486df0e8e0bc41d590d90f12441c482886d21fe4bcc813921f0d320a2ca1f84b50182100c06585330a6a3dc4228816702060374279811d2b7f1fd444450ff91fe229c0c29638a1b32d0c1d583632c621ed41d395eb074e59c25a1d63106c61ed45a1964d21b258c43da95c8a1b31d1c2c7878912161f34aee966907d52d0e2d383630b1e58c43da83ab2ce62d0c9ad90ff031e56fa5a1c3630e8e163cb1887b52ce61e2448388310b4e0eac170929b0d6e1414b3a92f32bca2d0c140943f04161abcafc80b1209e43641f4829eaceb063c1ec56738b4e4a6c35b8505074e2d0cb38c18f151d2d0e4b783ab05c2169c28a858f0e8e4bccaf2944f0d320a2c10584b503aa100c08d81270a6a00dc4368413120a4c845a1559fac621ed462496310f6a567c65a566f82e61f22acfc3632c621ed4b3283630e8e567ab36c74709661e22b35c18f26b559a615c8b52ab3f1ab4acf566784ce466ab32c5930b1e30dab31c4bb0a03140425e5661a2d2596ab2fc6dd0c7959760b594e4acb719fc390837a908b0a7c422829cacb30ef45e25657a4ba02d2979c2e125e5595622987d4aca711e4b28c72d0b11593e2048f28ac9b0e941d38b02ac970684ac9564981ba13b43dec7bd110957b620495ecac630d8cb189228ac8f139c730564587d60fb4229826901ce05a48cd5643a47e4c62b20c46f11ad58fe36988d6a36f46dc1b25283a76a05a4941563b80ae0164322563186c658c4b1d563d8b7e2baab1dc74716964c6447f88a72c7616c4656563b8b1e16ec9098c6895130ae454456398b1e15f2b1bc2b9167158c6b188362ac6b05ec31d525da4ba13b2b18c5b12c6258ce2df8adeac631d1c350858f0f0a23fc45385bf0b76484c563562f842e0932b16c3ab2a9558ae0649263040d58a60ae9450a7c7024c06f93e2ac4f4e44099562582060472a46c10302c652328d5d1ab040d586e01d803f0a6958564448867081957ee35d8620ab8b0b2c85d559f8f0a12ce47f88a711a10d8e25995fb06c54a0e229933e908b09840b480df1089216e0b4845328a1187e2fc961486c757142598c0910b62e74667836319a61af49418b53050a1a941cb83b90d8e55c4aaf8853198620c444787510c3d4a0e1628b5290b712cc66783632152334a1b1d5c509663024acf8c4905822e741cb86a314e629bc1dc836289d7209c3e143638d8e4a0cab8836106c6214c8b491bf111e216c9cf86e907da0374275919aab3f12ccacf85a90f7122ee3a586a311764702af6c53526fa046c05881d0ab3f0b04ae284b31812567c1d88b5307320b2c85d83b92bda586c85846e188121d2c2fb84710b1a1a8c93e887d11ae4704370849cac470ee4143837e882b1d5420a56218286060ab0fc403016212fab0ec7eb053d586e2d983d6a6fb16349be42eb85d600da32dc65b045d190e3b78642a1531af4854561990620a7ab0bd39b03a54d0e36391bf111e23749a191f8ac2b1d844785613a37e223c15886e7268708fc9a156118db61d9c31f560f88c2105a2bfc58d08e215fab06c4bf08ae101ab05c0c1017e032a246c48d0dd11406280841aac1313d4b03c4750975581601981a6ac0704f40d3560195620e6454655f18b1a57c2affc0f5059157f627d86d90e0d47a604391e8ab8b57143da95fb8f6e334a8e8c0f5018515fe8e8857eabf30eac17087b507b257d40c7820b07221a2c348828b246a57e40ea81d70252030c1b9850504fa1c1aafcd5f50bce169c38380c304fa07440948372ab8b12ccae255f7821e0432916c6c5245957d6041808106e557ce5cd8359179d12ce3d995d4894f129c259869aabe31d2c20495f10aff) (ReplayFast.packedGroup 6 0xd949af90df0a0a311a250c4710b1a145435484090eea17dcb8888d1060222b4455927d10fa235c43691c109421274364853504c6114c07181670ca929be3a9828316a121463ba82db10a2473246ec64915d11c3646e870d0ea632cc53791f30d865c649a187a512222404aebd29f074e2cea9a1c3c114dd1c3653791f326861c342d985ad15b51c36b8c85b30e861a7c361875d0e1a24e449a962d2b0b2abc1d08a8aa6871d4c2d98aeca3e723746568ca18b662baa46eca6f0ea61c9c46e8ca1199a1b0cac28ca523e6245444795d7198e1b741e0934316a1575eaeb9718ab0b16d446e4ca191ba16d453795852d725c642c79321120e223c35388dd0e4e328436183c10f9e327436e9343166d5ae63ae914eab0b29bc1e0874314de237464386c3165e59cc2da959091bb1d4cb8c8a6f11ba0eec2fb9585199a31ac3628473244a2454b5c8b50ab0b5c6453783bb0e861a9cb8e48dd94de1d4c3a188dd191a321c5698c5117d61b144248bb72b0a0efcb398b2e91bb29bc3ba97190bee1d4c28a88dd199a31ac603869f0d8a11ccb9189151222235c90182812de55c8e53783c124492376353858f240a4c846348ac717ca241c47f86c3237e45048f994a718b22ec490e823f16520f0446e533f8d861e92537d33f2e4629bc2dd8ac6ae474cfc53797230b622b7ab91ca6f2e4a2b4cb8c86a72e460a0c545532b8e5a4caa8e1c5150b1e470ab92ca6f0ea62bb28f6d1ed25ad4e7e07e850ea67f29bc5774a738b4e4432537c5bf199e1d4c669971914e629bc99f972518114cfe16086c70ee61a7c2fb839b07720a1c94f890711fe242c8df888f11ae45a43e691d7273e351c77b962307d60fb412e80dd098619349da8169267d5c962df8ccf05821d4c66987b916a60b2c1d383ab217d5c8e3b985f70b1e58fc4839320abdb1454af657198eaa5c64b928cc2ae331d5457287552e322ffcb918849178d5c663aa8ae50eaa0eecb8c839b19021d0c36882870f4223fc3c4858f0b6632a2b91c7552e465c962df8ae4ae471d54b8c874319865c8447f931916815c868a08480a1b3436498c571f8daa1912b8ec39b277945961cd9164ae37117413b866e8f3f1b3c3cf570b88e65c2ab8cc7530eaa3302b8bc907111e31bab8ac79d014d5c4e3248cc0851f0a3c2504655a9961952b88c8d128fa4d7ab87c2c12459580e0569602ae1b03e416951eda3da351aad9c4672b655c2e3679300ae130b1491657078eba5a0ab82c7a5112e2442b81d1412d05493e12b924eae030c24a5b56ff88c2011c02980ef11b15bf61099520adf743347d3852d218d5be61f090e6adef03d416956f5874a0e8c5aa5627874643722d1c5210b46589ab79c581030a4bcab3fc7cb2cfd1836355847509ee57ac36c860d22bf02c48af526ba4d65432b74c6b72dd15bc608087d6ac87590c94856ef88e2235ab50c5ff2d415a2e1d7968aadab1d749ec535f8e964d7a175c74705d5572635b95c8a04f1a5481351c18e964702ab7c74b2add55a63d895688a43168c1d7819b07221cbcb6a8520a88f013ca234f298ece3ca2b76c505097612fca1384772bce527ab75c50523d21c2ab74c5050e115b9e27384baada70224b6956e5843a094ab71c753258d5b761d896dcadc31eccb6fc5a925f95b762d496baadb71ae43bf56d98cb218827e3c5291f8d5b5e426837a91bf11bc46f56d58d121e6ab69c0810a1d5b4645a87c2ad9f213cb66c28706f548b6351922cad971ad43db96c98b521e62b63c455130d5b1635a87b70f315b0e1cb82fead831b64272460d8e0e12d4323860ca6b31b649ac527182c249c2b5fc2171ff15af63bc86d1050e235ab5dc7530f2d5ae63bc82850d4a235aaf4c6b70a0a11a423095e9293d4bae97591e08e4b1c949ec56b788aa1f5242ad243123221543e5851723c219ec2c053d98d9e47821e1c2db07864f62b5ac1092bb55ace36a8640ad5f02fc23d84baa3ff1aec8ff96af006d5ac60b78152ad5f104c25a459f8d7a167c3cc56ab804a5aaab4fc6d52d3d08e609580870471500e3619402ad5b1a843c256ab80e604aab54c27923414e369c6890491a71c9c4694857850a215ab53c17302a55a7e359969ead4b1b0c991425184e20942b51c6c323e55a8630086651e19183e34f82bb0c1e20bc957565f8ede597a476c7b111d94f2e1e286d1050e4f2a1a9c3b106a51e563a983b10f295a7e32c8704ad3b1b4c237920cac7f11ccb1f461d8d661872b4dc41308014a861d082850d5e4a82adcc3a1274923ae1cf88eaab6b08d4ada95b8ad3303b4066569784da0b32175c59325ad0ba617482eaad2b03641035693a9ea20aab48c6b50f621e4ab47c6cf2ce55a363589684acb7213cb2d836ead17066c2d183912d131a642c45687808a010c19056858d9e11bc9e755578d5e555a86cd22321b156268b4946ea60b05bcac44435886a1db436e9304ad070f043d154138d92504ab40d2eb0f4547f636891fcacff242496b51fda3fa2342b3ec65926e159ee13c9336acf33f3c89c852d225159de36c84f70e0d19fe3ba867ea7b34f64aab55f9875e489a8eec6a523b9522e3bc884f2bf14a163b79284a7eb0e8c47d461184521aac3084725a2ce479a33fc6790e4a23c49218913291519e633f867891d74fd44755675a216440c2968fbcace71abc1d391d89093)) (q (ReplayFast.packedGroup 6 0x48d2902c6a1240940ce8198f23052640fa8edc07b243a0f248ed826f10920dd28b0d38d0f190ba617491608f8b1b6402c805308ea1f1296fc6db0ece58ea96ac07300ee15ca267c6d90d12133c38144a18d5e1282927c0452b351c6614186af07821b443ba859108e2238448388ff11ae450438c87a2a48b0a0c9225149857245224fac9f513e600da91fc59909ea12fa917d2df0191333e048962a997b0f9c1f09100995b0cb41224ca1820e4d2a634c0592891310607a80fd287d300eb2992d4979b05ccab54b4b877651ba426d571109a5592575c89f0add20ce23a84f509c91a0e575923f106633345a586af0d06300c5cbc3a1050a0f14486c6d1121921563ae885490671a0c60183bb26d624444278c87106642a45cb946f169520ce9b589112406328465688d118811a0e341963d199e0f241e095f905961ee45a582b921851a0e91f922f199a1b445e685a925fa32f4b188c4116961aa46508cad08e217dc3bb82830d0620ccab296dd172d2f3691f922f199a2f3424089150da2328465687770ba216f4634847316960ae43aa8cbd03320e541d69149172d48fe2df8ccea45f2f3436883c726822f343af96731695488e2c892d68c5b485c463862ca417116421d51f38e2a1e1a365c7610d9519fe289875d0cfd479e27491eca3b309249eb51d787625aea8ead46f0e43455cb6a460d8ef21e1c48388ff2cc2183238fc5f70d4e482c94f47178e2e4f62339c71f0e221c643908672a3a718042ff866aa39b5c8447f519d850a0e841dd890d921a467438a93c8a33b4784387890ca2ab1f1c12651478d421e1a89ec5910f1922c63e589171162490c32a500784fa0dc2802c00f25a2092c137831a9ff709dc11b42ed85da0a241c94fe5801e0c8418e8275266d3f6e1498cea8d971b2c8e941a58f1e06943734fbf813e00da7dcc28507320dea7d0c00f008a010c18f4f8f831e4bca7c4c00f00fa0114021807b2b313d1e8cc86452e3618fa7a2d23f2d993c5e027924e98b31ed484b4c098e4616023d3d31924461e9a3aac5f70ea92f8623c92e0896712cc1754ac58d3212d2537d0c70c1241ca535c0ef2c7110160ef840494cf163c99048f787360eec8ec48f1877e5a3a440c3c72d4921469048ac4906f0e6c5f047a9914e4c6a3aac6ab23391d4e0cd968925e519f6b8188fe8cab0eec33e428f8d020a3a250c28306dd003eb8c800f0e861954250891112024c8498c858f165d1b262c791470f964dda250c8db0941195636484a10caa2fe400797192bae23fc8a08adf109212045e046c98caa1b242d98aae8d9312843a9800f0eaa164cb8c800f264223fc8a0935b076a1b223aaca15142258b23a9d32b13b6277cb1644a18caa12845388a7518121d4cb168cb48ea7128432a8c0915de003c2508c8f0b1e5c6435387730bee063c9798b5305020e9c97289072c7e1c362de8c6c8cab1284b8c800f0d4e1d0c1cd86550e1a323c65a858f0a2a1e3447f88a715de16f48f38c6c8e1b003c1cd97190d4e1d0c952467d8f4a1e8c33e87a88d9316bc2d6922f244a316232ac3b9001e5c641cd929f11fe45a425086a70ee617dc3a1872d050e4ef4b118185264e3124b4e85af18d91836143963e8943003cb8c87430b7e16c42dd84a08aff163c2c88c1e8a7f11142794535a0c2163c97344a18d4e2b4c5638adf20c2163c3e589090f1a0c4e1d38a8a861b1414971400f8ea6003caea8cd2801f1d4c00783c7078a2bb45e78849180d003e3a98aed0ea6003c603971914de1b441868cb3062616f463543138eea17dc239831311ae1aac5a84313922a47843af8849179d0c363a9800f180e29a4536962c857b19ac385400f8ea62bb43a9800f179e1d7c5378753191a5c642fb87430b6632cc28a82bd10a1003e3a982bd001d0ad628a84090b1a14d2007c30d056e003c15a86d114de1cbc39381ff06a208fc8eb8835109e0dec38e913c861b1d4c3688a6f0e1a0c3434e86b7279e311c23885b319650c3653787530da21e8445c8c8d0e1a5c641868c470d525a148e08c6b0c8e57f2186ca6f0ea61b443d0882b11721c34b8c87430b6632cc2d38b510d5618349e7847318d5003e15a8339066e0d9c1b483250942003c3a98313061a1b445378775191a29a4536870d2e3217dc17892670b66082c6598b510d560ae429f815b02ba3e3a29fd1d51f723e3c7d080e7040e0b249cb955b101a03d47a2857f24b607a478b400f8ea61c9c396872b0e520c0c1868a6b14ce29a4536870d1fca3f8c00782570a7e499c1058ffb28663f6a29fc30d06263e240b1820b1fb512863a982bd87322d4215ac3250e5e1c9c15e834f06aa0c34189836906ce08fc3a98a6914da1c343aa82f124ce0ad429f92550ea629bc6468a6b14ce1c3436f97190e8616cc1058cb30a2a128462386b70b4e2d4425a81d5073211b40c288368a7f401492c8fbe856b1d4c3688a6f05e214fc15a91bf122a16e465285658eba478229fc421018a16f463584c51e8e496480342bf8202056c9c842bd8ea61b443ba8c8d0e1a5c642fb87430e4e04b40a68ca50eba144c8f08913098e23c429e853f05ba159c2b28421057a0cf42de8c6b08465c7c66342bd8ea61b448f0891524fa0c945378c8d14d6299c38686df2e320bc43978727069a08fc89e88f711f20afc15e87d122aa481c40c88471102) (q (ReplayFast.packedGroup 6 0x47da7edd59b1ce53a7634a873d2d1135b630086fb04fa17fc9ce866a962b114427946fb8df64f243db8b1499f711a45234b15abfa1bea54fc68d0d0e1c143849239149f09f49724a4784f6474a41dcd0309323b423d3c901253d1bee41d93d90df6293c78646fb90761e9c37d93c90bfe1804302827d29c619ac9728cfb08d2291ca0d9517153e33146484a9f8e7a1cac0e5917b0be9291e13e92e50d1a1a1c9ec870890771e9c37d8a4f27922a7c2ff8601162a09f433592e5277e01dc5238e9d0d1a1a1c41d4b158d1a1a1c58a82790e0e176c3824b158d2a1cf49df8ebd0736291c4e381b10721291e34a873d148e0e4458a4cfb8bfe180413e8d6c953f2a7c52795d71e19312e07a9234953f1bec13e87a70bfe180454f866b25ca11a4aeb81c3039e17d254fc6fb279209f4346873d0bfe1a1c302872b29c64b94190941b1077575c38447a78df617fc30287a710760d9c11b86fb0f4e20ec1b38a4f0d2617fc3438601153e4efc67d866b25ca118c25c8fdb16aa302c6258399204f33fc75484971d613f6e3498687097217fc3008b151c3633fc7548eb1092e2c7c1498e5d1d3b545c7604b1587360e9c58a4cfb9a2638bc75e829716aa0e6c58a4a9f8df6293c54f85d70c021cac67d93cd1e1933ee2ff860108c2563c7864a9f99f62a7a6b6c4630cd533ee2ff8603299a10742d39326953f575c3d3883b0df60d9c5278a9f25ca3c3254fc6930d0e12e477e8d171dc22a7c662d4d11b0d20ee37d8a4f297e538c1d9963d15ea3af23d3c6fb149e1e9c04285ff0c0253c4ac78d13198a1a5441d92f2998b020c2ff8605046e38bc14b83ab1d791e9e3d386fb149e4f24813923505721a342ff86870c02181473d8cf704fa51247fd866b08ba118c234803901be38dc709844108ce39b47348e73009e095c3848e6f07e605ac3e880a7092e4ba254fc497184525be6758de9052637823d3d0270df61a5439e8a9f0722064c0cb8cc50f4e48d46758df1052a37a23d3c193032e331437d93c90e7a1cac90e896f2c9a1e9c8be4cc58c0a180c03c92a6953f1bec9e486950e7a0eac66281ad07260ce44b7807900e22a7a662c6fb0756293ca718e06953f1cc439d873d0e6e1cac0df92bd01da25be91a94a92c9920ee4b7896d21151e9e2ff8601008a422c03b958e8df717fc52794c30f4e3a749bb873d0e564f246b686fb063e2a7c0588b53072a33ec41d88bd198920ee3a4883a99f72e445cf874510752a7ea61873d0e564f245278d6d0f4e3a7437d831f26ee0ecc8138cfb1fb637a47098d6507be0bec27c83c9153d409e4b69027151d1bee9bb86930d0e010c0e681c91306530437d8b55167e16449158b1e8df7530491c86930d0e33ec7ed8e7b19ee1bec25d8e6f0932312cb328c229fb70fa47ed8de09d3b1e9c52793c920963a7470386fd1c153a76b7983e51d3a1bf4750504ba7a2530c6b687310e7a1cac82583b31f420c7c0d98127039202bc53596850699412e94393d1298635b452786950bfe18041d5904b2b265c0c1649397010a03d405781070cd65312b81c27b23725316a628a9ea09735b4398873d070a422c1a680792c711e9e3008605209646d43d356f39d7a1bf4760563d8bfe2d54b1e8b9e8f4f412c9e880f9298635b452787310e7a0d340f287a705915b5e57a8b550732302a3d3c3b5040a1a5439e85ff00fa09ec1eb908b07224bcc0df94c516062e445cf87450f4d412e9e4868d0d0e412ab47c271049933ee72c8e17052633eab29c26104ca384ab1ecc0b2c7a594aa61ca4f279217fc302935b1ff6530c703964d8d1a1a1c38285f30e0d536e30086030a9e10ea9c8c6010c0a46d29a1d08b0725293e9c894db26b64d0c6698a4f0e7a1cacb47831b2c9a386ab47d34319a6293c5388d6d0d261cf42ff86870c061cacb4783b3063e07340e48c8f2cc638ac4c19664ad1f29c48138aeea687293c39e872b044a5b5c9a1968eadaf18241128cd3149e29c46b686930e7a17fc34386030e565b5c1d9831f039a07244c18c8f2cc6599420e8ed8adaf089439e872b06365a3e5ce822916a5536e9e486470d0e1a34a6d4a4f8c8e4f243468687149e536eaeb8704949f575c52793c90c8e1a1c346870326b638cc3048ee11de7117ca664a4fa792191c343868d2bae1c0c13c85ff0c02181465d8a4f1de618a41268e54949f17fc5288a4f01fa09e4398873d0e6e18043958459241e2364a6d92bead13422c1c853d18c0218148da93d0ad0b07ec1eb54e1a9c23782b30c4e32361594e1ce8e1aac7b33141148b54930718143018982ac5707f4ab055fd8d0e1cac98453c98d064f24aebc0a7191d566e6b2852d1cd15666343872b038607143cd5535838a12d2a98ce331cfe0a4c68b552d9c663a8417d8d86a89309c445753d9814e32429e4d6a10c024f224c1c19513054f269c8864919914e462ff8cc2a71b1b8c73f5377aa6a37c46f683e31bd14d6e2ff860528354d2e703952d1bd14d0e1d5831aa66f0a1416c83e907be5b5c957532b814e322a41ec2d90e9a0a1411492af107a0bfa993c6930bfe1a1c301845f264312ec20e526b9bee340c6e680df02c649aa98dc10f2a614b9e234866889f33a2473283e91be510b63468693011213e40a8842d09c9183e141860ea5cb119c8e952e38d161a4438252e18516067cac9521d81f2) (ReplayFast.packedGroup 6 0x1cf408d872b063a20d647988349c7723cc0d58df691e70344746866987d23b8473481f58e020b2a068cee10cd239a44798df701ca058c0fa80d1007618048bb85ed0bce3b7476a8ed904ce4af429596f1130e1f5c6d2853707c203fc0b9815306723b1a665c091016523ce71d80d0906b06b46fb466981a209e407e82d30e023b820fac04f19964a9c72240d182361cec39e86050c063a24722923b1cd203446fb83e11d8e0aa469e805303ea19a402080eb013a00dc41a80ca8cd307d40688e891c8a48ec7348259009e19a401d8d03276649aa0fad23b1cd23a24722803b009e32ec12c80d11bee058c768866907c23b1c1548d3d11e61f5444481f525924bb2720c4990175034691d8e6901a232ec3f9925b2952340c0d58dcd038a3b647ea8e40a95302c49d9950b0176373441d81af1db14ece2ff860505264eca91dc0d110323a247228c4b1a0652a46fb935b24763872a54ce891c8a32ec02786690076058c9ad8e1d04ae466a5e4c1031791520e3498687039e12d49cd53d990764f360dd8ed8a78f03bc91a53998bfe181411b523ba4763aa414b9486a477340c0688cbb24b606b40e38dcd1db220ecadb4cbb9da2037407180e71a7a340c65d8df69d1309bc457466988823a22068c7ff01a24e6495340d18ffe00ec722804f01a219a46d2815b279a48ec3e893c729063b429e3c6691b4a04049ec87ff08ca11649e38ed4a90703a40738e692cf637da9ecc6691b4a1ffc08087310e7a1cdc300872b0baa3b54a6c92bf278f52f4767523b9b4a180430184411d12293c76e84491d9e10ec29b88e89d1317fc30093c68cd33a243348e689d1348ec7638e8901aa038407280db1a0637dc69e809d03ca032a744ce4504b248ec76380d11c8a013c01d85ff0c024f643e884411d114f6634a816302ce37dc76a81e52aa20f44979836ca78f563ca80523b82e6034472282a72bde39a2479c5ff0c021b7c37186651db919a6770827902e60344722804f0076180447986691dba0dacad3825d1daa059c3e880d524763b4438082d0a4771cf42ff86050e56039c0718df71a06506c8bd40d19c8a034491d504b81ce081a068c0d102c6059c7208df681a30ce47638325104a00ec2ff8605278e4f348258edd01a2084c9d9d3b31c39034615782451a7a18a40fe80d109c63b3a825d3c706723b1c0b9804f04fa0abc69e82a703fa032c734801b013a0c44681844120961f429e3d3c7279b095c12c93c99c3a4d6c73453c781aa021402785ff0c021f44744ce892b1e3b7291dc3250ffe48ea9ccc33d064a48eea918da49a73013c12e87d09997013c0268e45067a36925a4c1e702a91bf637e8325065a0ca46d28ec702e22d240aa85b707b12d260f281e31d8e2d2469e46fd9dc24d6c91d823f26b61bf476e950304b60d5c02787310e7a0d4474485f31da234e41b288471996481a91dce1d06ae1cf42ff872b178e48ec584822916ae06fc18d523b9c3a0d5c39e872b1ae20c7c17d8b568dfb03e413d8ee10dfa0b42825c0e301ae3b4469e8053044119a62ff860108823a243348edc9d13110495e84491d0f536c7674d3985e24f1c70e82fb1a71390676a85f11dc138fe6fb8e3b8be63b8269cc2f71ae206fc7544ccb81c6340c65d80dd1a7932ee34986872a6a4e6a334c27b0dfa19a25e4c16302392e5614b9398831b06348fb4b498c02181415782531c892aa6343872b2a51297e06c80e51a5d269ea9994831d0d1bee324868283c31bec1de81e08df71bec4d389a903c20ed434a873d17520e4c8258aa883c31bec0f08bd0849f1804302826d049d13e627c8dec94bb010c3028603014a042401b483583f604623d3c6010c0a09c412744f9a98e37920f0c6fb0c02181412981e107a6390412193c909f23a941cc8b4889f3180430286fb04a607841e98e4104862f247448359172a13e41d88cca89f3180437d860504a607841e98e410bfe090c65d923b2791078627c81e126b61e9c12186010bfe32ec39e869507222f241d58b9516920d641148e168f4f1cf434a81e107220e5427c82b70c02181437d8253179217fc71d8359075e0eac5818b9517222e7c14186cd05621e9c41a41e18c02181437d82531792297471d8e4107b20e140f08e3f07ca379252ec6fb0c02297c1218a5d211513e65e486fb0c024f3452f824314ba4f6482583d909f23994a5682a91a714f6630082430df62f2434a873d07260f649ec8e5906b23e3c5ca53d98c02090c15c8b48a79b180430286fb04a6390471b83d90c02181437d8253179238ec1f481ed1bc94f261218c00a77716e4650539d8bfe180c854841c9c97392c77152e9a5d237ea5e4cbc90df650aca665397a72e11542298ef4a72f4eec7814e4b9df618a472552e99bca18a470352e58912107295ec44f08aa3b52953c6010c0a52ea6b6cecf0c12387a66fcd031a1a14b466f4bc9abae4a9c5e48d6d0df61a3434387052bde05e46628c8ea54f2f246b686fb0d1a1a1c0c092bd03021a3434392a6a57b57bc38252a7abde17b43834a5f9352090c52f4bc98c0a17fc9d992a70d0e1caca9487b917914a9e5e487b90df60ec41b6521d9e1a3b843048e329793487430086fb0c0a09e41278d6d0bfe3c347708e331caa182465d8243179148aea708e06a43b35b42ff8f0d1dc238cc73f8609058232fa825c19d033e)))) (q (q (ReplayFast.packedGroup 6 0x363c0ad85ff0c064b9489f4be392be33ac6ad8db92a161f843ea816717c5313e02986030c0a011c04e803701d61cec39e80cb03fa062c08c4be3a82e38025b9cef326b62c9e346868726962c963838682906f063441b4af984fa4682523c31529a520de0019671000620dc6a694cd01161a1c34687030d063bf478686e329f639fa4f8c60129d2546a41bcef30005065634685ff0d0e18043328a470e110636001868d0d261cf42ff86870c021814301872b031a13048d88195299a1074af3808b08be1ef42e985df2cc6527c41b81c3046e0c84a778d6929d51ef677d84c51ddd065630084c1236237ec2628cba831b000c2ff8195031a49546fd418d80063bcc3de418b831606323dec0030bfe180caf389f1018a1a3434986950e7a17fc3008acf09ca3bbc57c8d03091206ac0e195991b9e3ab41c88b250f7a319c60083a1164d2c966318b2507422f8a3dec45301ba19243de84ee95f32be468149f18bfe495477141958006065465d8ef313e220de0de81c1106d27c6b388ef3084235e4349868d018a139439e86010c0a1cac6ab91b51c9627c4749935b1c460c7c17d8b7293e318044f88d79008e17fc30188e308c23bd420e8c4f0a56169c77c4d578d1a1a1c3838d569ae307940864d579df617fc3008c650df6318269ec15b2de12dde2ff860116ed32ee7798dfc96ef1bfc9344ac9867a4a9a0cac003088a06545648e032ce2139c06e85ff0c06533420e8489096233ac04880b50fce223427786df28424d2a564c1951592000a5adceff0a7236c2564c69308421a3406284e709ca17fc3018ac9083a2be62d3883695931a5439e85ff0c0a1cac0d581c52b32070c0de83911d7235fc9e285ff0c0a08ec57c8e2a832b1084273844501ba012c00186870b1632ec0ca8837035606f46ab8d032d5e2b24a664af985fa2d6c5bb83a115f12b2602385ff0c0a180c03b808b08c6118401b82371bb2374c07f8dbd02ce14ac13187d6906f1a4c2ff86870c064c820cacdb9032a037467580910932595a0cac58b0d261a3406284e709ca011c343872b036e1e6c0ca89fb1c7e062c56441958fd6363c0d88d5b0d261a3406284e709ca037430286031a7a065441b858f0b22052cadf84ec9a7b1a4c34680c509ca17fc300807700ea015c4f8866b25d120de0db8df113de422c41b4d038bfe180c20e4cbb8bfe180c972844501ba13b444287e9285d2bf6353874524312b56786938d1df92b3e2ff925493370cb44cd4aa98bbe3bf2535c1712b5d1fae02a810f1c7d002e26287ea8007000c2eb8ee08007002c001483b83fa2ae2005c5db1dc1000e76a8a6b1bee05ac0058ed9000635c476880e71552373406881b11a7a340c41d87df03d12aa65358df71da2039c00586870d2612d476a816b0e763b640018d710c02180c0c2858915fa0724554820710161fa455c85b90b7a10fc767942f1a7a07f46d2853929252ae655c8ae115aa16445674ae18b1a164c5704ab995822ae42c78ab695fb29ac0058df71daa05ac76c8d0310764f8a535c5df1dc1002e0018d71038237dc005816b1daa178c770400b800635c40e08df70396340c0da8dcd039a3aa400594e494bb1cc439d88f380aa01642b047a780ea01dc8e946fd80a64d3a334cae915b6108c563443b820e58aa068c05314b9005630086032415002e14b82952791000e00180d11d1a099413093c8800719a40688e8d02ca000c6d28101002a047465d800a802b034474685ff0c0a0bc4479400b8202013476880d11d1a059401d86010c061fc43fb87fd240e1104a8084451d9e10ec29b8137064a0cb43d38e44800719a476880d11d1a059401d80550dfa002c3fb8a6b000634f402587d124b6206457e8e1d05f60a8408e8dcd01fe00541158e3f1a0607a414b883b279a3aa271fc6050c0601047df4afd8cd23b44535803b0dfa03447468165000634f402587d124b6002c3fb805502361cf430286030e56011457e82f1063a047407f8103006e373404f8d0327b207a257ed35b1cd217fc19182a91c89000e00587f700aa034474681650bfe18140018e1d008a4c6c6e68103023a0bc411d400380161fdc0018e690cd23b4453586fd00aa0344746816500760bec150811d1b9a002400a931b0fa2010440c8d03052608aa001c0d11d1a4d6c70e82a11b9a07bc0014a6b81aa037407180e71a7a340c6fb8835813a5162005c669197619a476886fd01a23a340b2803b240e013c722800b011622ba005c03b0cd23b4437e80d11d1a059490380511d9e002c0048007103a1f8c44586010c0610e421d94db098214dc76a93ff09e214ac76c8835271e02cc70e8d0326b607140e79376906b012c69e804f1c8a0b145358e688dfb110422884451d0e3b52334c0d102361cf43958669063e4d6c7348e8d07d238fa334c0d11d1a1bf43348df68dfb034474681650c02181441a86fd236a391241acec71c3a20d46e6810301a23a340b28afd023a1fdc3f18e691d12340c1498e3a9d1339a40688e8d03863a22763c5ff0c0a08ea744c3e31d5138ee04980e101652bf60688e8d0bfe1814479c2fb0476387241ac0d11d1a23cc6fb883505f206b4754483591e637dc068811b0d261cf434386050c061cac71d8d031d12387418f88351d520a5c4a28943035e065476c84bd15fa2bec2c68af69d1317fc302823b01a2) (q (ReplayFast.packedGroup 6 0x1cec2f385610b6a21c45548dfc8bcf336c4d38cdf19d6179c64d889b0bba363a64dc5dd1c01179e00184030d261a1c25e85e90bce382a44dc0e1134e018c03380030bfe18042ee8de91bf62ddc9c883f30a724ba42148c27193621bc204889b0ad133ae66f8cdb01c6269c00184030d261a1c25c8dfd1b563b8c77a85390ba63bd40018ef9093614a460a4cdf99b6035c07186010c06005421f84e31a85336e66f8d07134e33ac00184030d261a1ca6485d30bba343425e8d0f1a12124c29480dd19b607ac55b4ce7802a338e22c94d899bf33cc00183f319c6269c67580630806339c68485d30bb2343c66f8d0d092614e48c44cf399c6269c6758d130a7233ca689c00307e6339c68489a719d6018c00181c11a1e463c679c5d91a19339e4d385dd19d5269e033800301be03644d38d2b29fe336c5bb93911a2633cc70e8d0707e618a46ab8ce31ffe339c0828dd3085250c4a6f4dd39c3a341c29c85d51a19355e69580df01b2336c96c94fe9a57039c69580031aae100ca418eb101aa313c1ed8eca989f02746274d2b8c0a269c30091b501b2374c7118d3f0006269c5bb8d4b0c0a17fca0d8d270c1234ac31485ff0c0232e271bc06700ca38be45a8652849f015c12788d927a1388e26988709c3b135c438c6010c0621c26fbc1fb01952dde2338b769ba702746e94dd987e610926e9c0d514bf136406749a781ca297c4d380e71cde374ca678053008202748fb8dd9040239926ecd5371bb207246b24dd9825a1cec39e811b2c81374e72f8d989b9f4e0cadb4dc58206544a6dec445240d063622492068007000ca0b818c9b4b17fc3028e5328364a2a699c1210fa1340e0778ffc831b063400185ff0c06169c20e4cef84fa04ba631c26904c63a4ca7c8e22964f1144276924b0ad1063600185ff0c06579c0c64acf84ae38da0c6c0031de606324d3c0e501be33da457c16b02ba36ba308c539130d06360c68003272e34cc9cc86111aae22bc4d38d451a4e2b3c0b5803d04c601bc4468d431a6617fc30194cd010a115c20e848909e613b436f82d31a05269e0c68003008e17fc34386050c06269c0b5951502ba36bc0838055006e5abc20e49a7915e063410285f5000634cc9cc86111aae269c9cb80470e621a34349873b1b4a318c945826304ce015c9538dbd1c26260ca66818b067a021422b82d309ca15845934c63800634cc9cc8c630096466c0c64c63807a318c67781b11b7922be0c686111aae000c6999399272e352c7818e2f009605ac01e8207101e22bc3ea4d038dc634bc2628e6c995701440278e46990b0eecaaf4c65805605240654b5b96b63baa308c0030d2617fc34386030c2207846e793208c23000c69989a7299a02246e286010c22331c3088003008e014c4c185ff0c0232e46558c850d4e1d148e196b918ca16d464e46118006014c02389830bfe458c48889010c22340c65488971901340e00180531a664e64023873d0bfe1a1c301872b253e0e5474e8af50642107409396af23ed18464d3800322c6245493e8d3300a653340448dc5008e4e64349873b0e7a1a1c30286030e56374c68184bb2d5e00dc3088127064206dc08c81fd15d918465a8956f0c222e6a681cd030005374e0018d33299a02246e285ff1981373e2df8dcd8b764f4a6e2d39d06e932eeb8a87b8934f000c6999399134e32ea699c08b299932ee0c68d571b8a4e5c0018cbb1a9634cc6938269007a466c567c051159e34fa65dc18d197637160b58d7582d23a5a65dccbb031a355c9cb80030d2617fc34386031b4a35d40d8932099df00f401c8cee9b4b012c0c680030c02081c40588110fd24ed426091b1115e481c01e8e23285e387a457c255115e4a2a6bac04b1bb237146de8269007a466a6abc0e72a5d32ee2ff80031a06533404592550912063430285ff046e22bc9458c6329ee54549cb8cbb2866180477c8ef51c9614ac6424cbb9a3635d46bc8c67898a5142631c03b007a357a4d3c0030d0e533404289a71a065abc63181fd0195318e0298003008e1a1c68196af23ee1cf4a6693270e7604640c5960a934f000ca668085031a1a4c2ff86870c06107425d96af0392269c627c20101952f8e78195391ddd2c9e3da85ca906f027405281d8831b06342ef883692bf0414938418d831a000c2ff86031a4a579c779895f164d2dce17891b892bf257c6fe8053008e18043028603272237945b980e319d6027401b81071b1e2f8c6f693d1065a2f2cb3092e897c7257c0298dfd16e6038c675809d272203bc06886950e7a180413c91a108ae4ba406585bf040207846f98393077630025b9cb731bc24e446f2895f282e38040688e071bfa114c131803d00a6011c302860317c633ac04e803701fe041c6c78161288e0c941968ded02f257ba5f1cde5009e36e47038dfd08a63784131803d0bfe180c0498be30fa2496ca07841c97c736e40498de5282e38040b681611bda363c681848923720bc418580b9052e37c24afce071bfa114c6ad8c4f19d6038c4af8be302ca059c6f696ff1c012f8e5b98de1272237940278e0704c600f402385ff0c061f4492d8be31b724b94adb4be3a722379407780530c0a180c052931b006e363c07f9447066255e46f9495f9bfa313c67580e31ab6381c2298b731bc2098c01e8053008e1a34343934b0e0e25bc4af8be32636) (ReplayFast.packedGroup 6 0x1aecb25892e92930f0c35086c3123a0aec21a87430eb2251c4a1858b2d5a241c44786e909ce0104023894912fa11e425c868b2c9624824a4c975128e1d64b5c897923b624824a1c041008e591c25f491d8786250c48e89ad1221247621a894912b224744aa92cf1552254248ec947123a1d624a4c94712a61d64b5c8955123b476c48e49478eb210d43a183c30d42251c516894d1291251e3ac84350e860f0c35086c3008a011c95082bb145a25c46739543120e26e444786bb2b1a18823acc4350e860f0c3ac89470582264a3a1c7430e8e1d146938a0a8eb30f0c15d8283086a1a843618041008e264c1e09319074e3984b399219120e139c3ac899f28a6584a4c9c43507861a843618041008e12041e389152d4a223c2c595cd0dd124d64ba9543141510d61e08a1113b610d44c983c305d623fc8a091e30eba24d221ac435134626544c983c30d86010c020940326460e542c585930b1e26644eb4435932a264c1e186c3008601044e68997086a500c991899d072a162c4ccc19b03b126563a38a10886b0f0c35086c3003e16449048ce324365a944ca8999086a267a4cec3c30d8626745028593264526b6480941e93270f0c4d689b3136248dc4c98747110126ce1e186a1121926b61e186a1135a24361cd890c935b27dc91b83c1078626c417588ff2282241c44787470d42486c8f18c010eba26cc1608c6f245a191c9b889ac945b0f0c350873f072a26fc486c3c5121927de1e186a113560f14486936d072a1cfc4b943c3878628424a6d25325492436143890c8a6b1d1c29a45a18d66336a1e1c6830786268c4a68747078226fc368828707364ef43d086ad11fe276c9b485a1146d253617389f70e7e3e841ca8357129a242c3e6896507824ce24a6c747263225324fbc041008e0f0469e890711fe49f48a087a3242e29546a1875d13ee28b4ae493712cfa276c32391c11489350e9678935926a476c5164d3d8e8e4c644a683a51285253617593690b164a6c4a64cdb808a011cb6c43c38e8e0f0c69e86d1078e1d7c19296731286336c4a44d3d89022444480915912c934de0079292946f163c51b4d2f85ae326a695c58f2cd9349e02280470d7618921e1c75f07360f0a692c6c30dcd347e0208045008e41ac79690c5052e1e448594d1ba18e125c7994d138d8647e2683d34924ea454a679c04d1a791686020804708f21684aa24ceb8d661882511d1db1445339e8ac8787074225c2671c4710b224c0266fc04d25b5336e1708f88993717dc9324c4f8d421e2a5eec49703d12dfe39f957a96fb108c8e5495d8d4e1abc4ae4b178bee483441592ae95530104023923e941b10248a949778d42486a438c7512db51cfe00782df2d0d1bf602b80550e7e1ccc1aa45e783d2131492e44f981de5a5a1bcc0f108b2135c287424f8072012ca734227a7ba0a820a0c0dd024900564d380030e761cf42ff86050e56179c00a8d8f038a06f40d581c31b62354c08c8d9f0a621bf468f80db028236646da941b1b2645ec30495068283005406e80db1b562ddc6cc40158bce269c06a800308061a4c39d86950e7a1a1c3958015037a06c40e581c91b72380c3cd85891be20e440a08dfd096a03742498d250dfa049c1138bdd06f2313c6f942279be20e945b4858f16cd05062f38015037a269c2ed8e0a802b179c4d38003002a06ac0db81b91ab6380c29881411bd2036c0748d251ffe37f20a0c9a71be2356c00184030e7a17fc302872b2836336c6f0832116fe349200ac0150bce01044d3806301aa000c201873b0e7a17fc30281190dfa05046ad8d250202037406d8dfd1bd21194a0d8b77049e37849158de5044e073c6f882fd023a4f74aa6422781aa179c020824f134e356c00185ff1c0614c4506822711b213e20a0c73b0e7a046400a85e7038a566443880dd0bde0502438c73d0d2a070c1c8873b0d2607142c486fd0bfe181468d8871283634bc2f7950890e3000c37e81c51a9214c40e18d372b32010439e86050c061cac8bd88711a4d00562f3804100061a4c39d86950e7a17fc30286030e562aa4a0d8cdb19be046467181c5038656648bd8589072200546a28d1b1a9234dc693852d10e30bf44bb8b5d16fa2e1401b83a10b2202fc58b40158e7a179c5548cdb19be338c0e181c50e5618142ff941b22f6566400180dd02822ddc00a8f031afa38a475a8eff0c120bf4a6b41418e761a4c2c4800308061a1c25a8ef904162ae200ac6050bfe506c0018871002a2ddc64d8d7f1abe53cc6c185290281326e00184030bfe14b464d8eef1d5a387c6b695069937040464d4ce3934e018c0018e011ab63494296810101ba047c6fe87f110e200543fe94bd1bf5337e30285ff2836000c201872b134e1cf40d581b71c02356c6f08d251be20c842968b7f85fa03745bf8dfd16ee48aa66dc5e70082035439d873d00a61bf408c818b25f12aa64d38aa91bd238046ad80db01d204046928dfd1c3a37ec64dc53919352aa62f3873b0e7a06ac08c86fd1552337c6a2853919b5337e29b80dd01b639bc73980150a7239b266dcd2f1a7e339ca844aa980ce2aa406d8d1b0202326c6a246fd8082181430186fc9937019c001852d27fd2aa600184031ce635947ed889b82024ffa438c7310e76338c2b045e799b6179c2ea80e3134e37f42f88efc8bcf336c07189a70e62))) (q (ReplayFast.packedGroup 6 0x1ca4395872d0e4e54624c7c6b72dd9261634592fa92fb003c8bd497985b25b0a475c74911d525d63bb963e92e71a94a4446e18eee1b824b8c50b1fed25b601f953a92cb5474001495d87ea518208ec01b08d209ec92b401f862a52da009c1010239003624b800d0fc202d40038013003d25661fc95e692ab25344a9c637257d2546aa994b8929b003cab14949867a4bd24a3c01b2836027c8e881b923fd250e0738dbc92775614b004935a0a20f7c86e492fa39a4b5a490c01b0d2a4d0a48ec6bd2321239e3b6963a917b0ebc0cc48718d0a1a2427248438a6204040ad944c905b1c9c39685608fdf1ae41a947cf950e29fc2118a828f232344a3e91c08eff07fc0a8431f801e0c7a3acc54b26751b960b582068cbb003c8dc462582e6554c9fe814f02aa1574a2f46238cbe4a6205bc01b2b65004614980b7002208b22e3c0391a65168606c8dc4884b1fbc43a80c900261092297c3f30886103a280c2750e820c0ca0386170cde563c36a91d8899300e407187d2894309d418794a3287912461f985312b41033626b80cc88f705ecaef446f810a020c336434b86964d941a744218e8e31ea1e7c74924290ec614b80b885ab037cadb42ad8896114c88e42a585560aa485042a39ed23d841538f7480ff2134641407d80fa414c1ee904c80fb0fa4b7c407b83e257da03cc00f05ca0c82023c1dd295901160b081348087006c02a9272808300bc23d85012d5d008632e8702803f00fc24b844b25fd00762dd84368037259400e801b077226fa00dc01d137e007c14182b90eb20e9c00d929f1489006e00d88ff121645a43e6837b07d60b541ab8fa0803f00841dc801e80430114023801b001e188c32394350d66349c14182b90eb20e9c357801d0ee626ec4d586c70922526c4738711120220b425094810f15007e0228047003650d435982b90eb20e9c357801f0042590c3c389a112160b7c3e692a31f4100860228047003650d435993410eb1007e02280470036003c311864705721d641d386c70922526c47387152d9d007669b801b8a5e008403f85a10f221dfc02180790c8e006c53089e112a2292c3248a591e5210dc2e3893a8037010c4ed89650ee601e4323895112ba18941d4801b0d8e1d2402080471cc2139c2d384be80370a0c03c864712a216843bf801b0f22189400e801f004227d452186d305722c5c23985b1146501e62d086830c4a14bc5349717283d010e03c879100860ec405389ea80f3168403c8041008e01f403d82a305a2346a151c7910086168416089f280f71e4402185a113e60b0403c85a100fa0b443c885a100f201fc244850f2195010e3bf86250b4214bc0218a610e9216dc2d88a2925a628ca021c07900fe16843c884890a1e1dfc00d80cf0a5e007c022807d09d20a8c0218e211c4a3d6c49d807b20fa0f3c83182d1055241b203dc6a305560ab4916969d11c9010e2d0807b00f2010c03e82d105823e9203dc6250b4201e403e82fb00f60b4416090aa80f701ec03e8374854713a4351807900fe16843c884890a1e18940218045008e1dcc3a482a30f0e1e14152849b21020bf47e242a5808601040228f1905fa3c92151c4e90d461b4c237807900fe16843c884890a1e1dfc00d80cf0c4a007c03e890711fe220c44786e90dca191c15284c91a821084b4e8f29054609347af42a589d21a8c021801f008a01f415582a505525a747248ec91aee3884125833705f63a423bfc3b10b4229942978a770d421b1c02080470f9e241c4478a1b0efe162c2c989e7097e477c4b6477f87621684532879113fa18942978a770d421d243bf91e713cd1f3e1d885a114ca14bc53b941f0c491e462dd83b114e11dfe1d886250a5e29dc2d08a65283e241c4478c6f0c8e20c403d807900fa01fc4a8920f2aca25b2312c921076216fc4c745a1930a0ec45388045008e1894675807d00f60dd43ac85a114aa007c1268a450d4e210c4d1877f137e0ee49b6477f8ed60f2c93f45a1874a1684522929f120e20c4ab289648c4b01f403d83750c8e189452288bd12c9189603d801d003e0114023807d0d661684312824d14aa1c9c397928f13460d441a685b728c51d662978a688e8742fc799829720e51cfe3a693608d3b1ad436b87048a5f0ec429787b3014e286a297c871148a5b744c2928712ca011494b43c38d562c5a1d8c52f0d060f0499f83c310e2291448a8831076226fc4b29565130a0eb45bf43b18a5e1a0c16083c310e2291403c807d05a20114023869f122a223c77b8a6f1222213c41885f7050e55c4b5e898516fe25941ca878f07620a7a25ec69f07821b443e791eb242d0f0e1e18a6889230114023877f0c461a74ac6448f85b24f2a1d8c46d0082011c3c884bd076212442478d1e87630ec44b9452f8a5e0f0c534898507622dfa297c965250e0ae41e082830da20f0c3ba8045074614bc3ad8a690ef621c435a8a4514aa1aac42682290c021b5458b89bf20ce41a423683830d3514be4b283c32d062454418956514d221c45224435878a1b44ab892430a5d0f0e3ac894707860eac39f43c3928e1d6421a874307861b0c48e82bb1286162c8f786471292550c4a68951126a28c449796b91445254602280472bf5253648e83c31292550c35086c3057610d43a18759128e250c2c596ad120e223c37484e70082011c23c84b90d16) (q (ReplayFast.packedGroup 6 0x1340ae812512353dc60a58f709f6f039c103880f10221f544a182ac9e77039479d4f179e2e3cea7d9c0e701b23db27b8cf7102453d7e0b18f5e9e2f03a478b4fa5815a00da7d0c6050e813e76130826920e13e461f18fb687f70fec21b4f8ba1d2098c83b4f89903208ba7c3c05704da02327b8cf711fc20bf47f64f759eea3ecc1318f989eeb09841348f9c9ee30be417d8fe29e3b56ac9da8f1c882355ac80d400d892e570400687e10c9e219c2084f6981c6035c7be4f4d81ce3d3264ec44b19393d9e0b2816302b63f627b2c44b081d3d8679e8ccb1ef93d5ea9380b301223de26dcc0531b710c4618880c29ea7015c0464f2fa07e42fc1f290ae9e3f3c7c89b844922593c7e229844522613c4e78980df01ce3cba789cf1f01c640ea788cf111ea6035c78f4f0f9e263d5c07180dd1e1d3d5e79080d71ead3c4e06f80e701b23c4a7afc16902ba3e1a7adc05301d602327a6c0d91ef93cee9e093af1ecd3b1e22f8ec69e23037c06c8f109e5b0834107808c9e4f42bc81f83df21853c967b5903f1f4e168480d4ec781ee3b1a78cc2b7256e0f9c1f1904c9d9f058c7674f1781b63d5a779c05908ae0232770c173067a054a5a3c649168d3b7614980ba9db3012c7a64ed581b603847874ed1820204da308c04d0c213b3e0b3815b1fb93b260ae816b1f153b1e18887da9d5b1814343873d25620c7a0c6c05103193aa60878152978b00fc97f4ba3878a0f1c5d143b797fa0edc5e24e9d892655b2749c44b07e6327225cc6870d2612e2748c00f060e1d0230dc61b083d3a367468e9104ce096484c4e919d1a422412e90ac9d1b096c1348265211d3a2684d8259215d3a1e19c96a69cdf024464e45878d36161cb014e6da84a14ba734c2692ca939869a28036946f0b9c51b4e538eda1582725c1650fad39267248e4b1e7e124c79d4e4b892e12648944e49a2463cf424d91349c8f3dac26290c89c8b3d242628fc89c7f098413290729c53404c298900c93c3112c00647438e863c9c4f043d187060f421d0c3a1050a1abc8f9837a93af1d7c4eb89109c4b05f407d80b6972f1abc5cb4e2182c214e42b64e1f8926112c07184ed1112221c433925b231a231210cc21904693876134803b02ca508a6fbc6930d1a13926f9c16b24c13796225961509d937860788053030202da287c0fd0dfe119c2874dd98c3246625dcc10f1771374ea2f949c9b8b003c9974d1ba5a209c468d482f84524abc417935e9b7b1a1c3c94db981de02326cfc61928f5366602b827101192e463ae92ea917f1d2c3a78b908e7f1cfc45f91529b270a5c3048b409b07406c81686e3205d01fe5c38b3300fe2fba6bbc1ef03a1195e821903105f63e421d6c00f05c20eb432b4d6d8d6a1edc3ca4d658b3a066c28f83929abf50641014d5785c608da1bfc287078a0dfa6a9c2d9072e0dea6a2c7b726cd0dae040836a833b0bbc0ce838c9a871e5c3cc872f271112363618285058a0eec1cc94f512f24f3c472848c8cff1d3c16c867e9a8358ec52b4d3d8cb2187269bc3bb23c2455c9c04d3385265432693c093030d347e35a86d70f621c0a68dcc6906360b8c1254ceb82025492673c03901c2481a671c6a3111e123446b4cdb81c656da64ed5c1092e50b20c4c1050311242e3ae875b121531a616f831a96ff00ec0b180e50f812c5e2a58aa983ce4c124d9c273063525e614286c3058a5a4cad6490b95d216e464e460d87720e6c306483d84d658ba32fc129063d028605080c2848f091c32f92848c6b18d48ba46738e9a08a44d9883d12f20f84ac48838856319cc14387730d421b1c160878b120e23fc48591bf111e235c8b487cd10c20ac46a38ef72c460fb41f580dd098609749414a878eee5bba541c471260129fe1da838c94d31d1c2c78a69262a5ab253bc27506d529c6286930a921f0e6c1dd91e11222213c48087890e2a243a4ddc4e9137526661d58998918f0efc392462b8c56231c9674a6fa34e576a534c5152c35062ea4382fd103a1fdc009401b8036062a532c01b2635298600d8e9c9307006c4c14a59803631a2174c01b05d1295600d932c9497006cb1645a38036168a522c01b26b110ce00d84329487006c8ff4a3780363dc22afc01b0abd141e00d85068347006c0d14a338036552a518c01b24cd28b600d91969453006ca044a2380364fba46cc01b11b1088600d82209437006ca8f4585803616122c1c01b0b05284600d93568a37006c28d4a0b80364aea502c01b256502be00d80ae93fb006c8fd49f78036495a471c01b11c521ee00d887a8a3f006c28f4131803604c223ec01b08f927d600d91f693e7006c8c549eb8036461201bc01b006d023600d808c8c23058430849e7a16e42d42628f6493c33cdc149907a9333006c74e899893b71d148de49d78bee1d3416b88ee939b006c2329246937f12b4ac049bb8d5a47b24a1c0511285004612f80109373037ca1d49b387324cda38fc7730e3d26c601e8f168cef1aa4b27428f8cee0a3a4c2c697130905060258140907b0e7441e42b58e960ad24d6c6a92be126ae007917c8027056c00949a382065492066c0f1019926862218dd8933f03bc6fb469d8f621a724cec00f2669266600790b8932f003ca354995801e51ca18dc00f06350c860078320863b003c18e4757801e1d5a0efc1df2959264e00794068e53) (ReplayFast.packedGroup 6 0xb8c18d45e784e6179a31cc1631f61185ea3286e88c2b1a7c3528b408bcf355c11e45879e46126c82a4543987e30ea1c2d0cf070a3cc226ecf7520b90f8e1f190fc894f03740748f6a87ff2d1c5a043fb81c2038c8654133a91a0bc4099434b9daa3c42099c093040e202c46583b2813f04cc04f81b1069604cc04f81b502f615cc9b183fa870b42ec8378d9321890d2e04f8133021205ec09585732622175c0da81b32d7616fc2dd85b10c760e12183c30704ee502a04fc1330696027c0fb8dcc813f04cc1a581b90dbe175c09984a70b7e11a42ec834b2aee1df496a8fbf2a8e574c33685b10b7617548e9936f0f8e1b6c3b381b7013e122435d82d307fe150c25a84dd1e2e2ec42c391ab0bce3c647f945e79ee2246c7d38fc91f1a25b22c3d05d23063f7c82b884320a9150e8179313232619121ffc6bb280a185c56284b5027a161c1ff887b0e81129e099834b03720d2c36f8fbf2dee04cc1a581b7013e12242ea85d90b7616fcabb85d71fce3c5c7fb82ad0a8600ec0b182070a6220343f985e70f561eb42538f29261e4c4c0c08e29220633ac87544a7840e204410f86391e3e481c253826705861f3c89845e78bae3f9c3e3863905823c7c253409f82660d2c04f95470185150e78b8fe7055a568c79d4385957219a4897434b82660d2c2dd8a6e8697265409985d70dbe16fc2d3834b0cda17643e381db070a175433687670db618043be84bf0bce150c2dd93128bcf12fc35d8615108a580a1a5c9950b4e17542eb8995091216fc1a585d9097e16ec9898f291e1e3c7c46e91371e823e0c2f3913087f7118425f434b8b7e265409995770bae1aec7df85b10b7617642ea85cd07f6076ca1384bf11ea11842b9818106960e1473d824d0dbe199a1a5c6df0f5e0d2c393915122ea199e3338fe71e7a3a3401c89e68a8711a42a14995826617542d885bf0b9a265467b85d72c1e392455f49958b9a17642dd813303b60ebc4ca8a6faa8e3ff24cac5d90baa3c3c2eb85cd0b7e16c40999577157e265455c8f811e7e44d480984e902ba333a4cacf2320ba126482c43d181b2037c78a4133826616c42dd85bf0baa17341e8817b132a1eac3d695d102f6175c3be86df1f7e551c31d930f0ae63f8423084bf039247c41698ed90eae23745378fdb18cd3b6635d862126aa08d401895da98cf434c88790871ebe44c24f3ced91e3e3f447a6919a932b16fc1e8817b0b9a17542ec85bb026626549e995df097d265636f8fab0bae1f1c31c85d7260a05ec244857308c212fc0e491f1270a0b0449d90b7216a40e47f489e7088a58a2253cf6b2196319c86443d18bae04cc2df85d90baa173480a85bb27a63efc36f96f70182129c3d683d12ac205d4acb846908c23fdc160900a87a31b7c9e98fbf2dee07542eb83d0894f175c09985bf0bb2175480a85bb27a63efc36f96f71f2e03043e38639206255840ba933b2aa600c408895970ed626548aa94ef06990f4678b877d058239fc79291811fd6406c8688fed2ab6129c19283d0a0630b0481848cb86ee232a818cf17207e3fac80d8f6b2192432ca1d9263285d40bea0b84a6a05b12fc35e92fd097611dc20d50158b9a17640e9500b9fda3c9276ac0e51da93f460ae81691fe93cee80a8feb0dc6404278bcf3b1e2d04ce2eb81330baa551c2d885bf0bb217340ea81d702f618cc2eb857308d23f4436f8faa8c675b74319812a9f97096c84e4f7587ce44327afc2910f9d3cbe3d6869a9e273c6479741338dbe3eac099817b2ba217342eb8f5f25fa04cc2df93050bb217546c18fbf1dd24efc0e48f129ebf04cc0bd95d10b7e17342d885d50bae3f42789cf3d1fce3c4c72493e29e7b3ccc7a086e31e7904ce2e68132855b3f2c7d341338dbe04cc7df85d92dee074a099c5b10b7e40b42ec85bf0b76551c7df86df0baa175c97e8ee926de360c7fb8fe703a65b749e991c5047a030c79d8f9b005e00acad295cb1e523b641568f5f233623747ba81332016040c2a6502d8bae2ae416090d09fa32ae47fb4fcb9fa21b8c7e54ff7a26a4344371913a9fe743447f6cfa70a62431a7e2c2c110c13e5e36f86010bfe4b9c56a42a59f2e0fa47da42a3854a0a8c7e290c09fcf417c81f4fe3813e030a7f0d4170d253f6e8d38307046e1d0401a85228d271a1c34984b49aaf355c18e4e61a96606747304d579aae0c627e2c2af21190fee79483fb26262b124fac73d0e7627d2511ca2306393e2e08396b08267081c40687f310161ff40808133002615341ad8f8a9db3013476c4fa19f6e3e848cd4fbf81163efa336c4690cda3efe04385729f57508433385729f4705d47544f2184f636e2152c2a505450fee98883fa97633d7c790463988b610f2272c35917610fee3be96111e520fec31c4381850a0e0223ec47d09c93e86227844922353e4635094951f213e66b898cc69f231d248a34e7b805a3e8a72ec23528163e82325ce7b1cb90ab632582ad2256110c8904ed980a23b627c6c26504be3e62790cf671f0a057c7c64f139f2205740b48fe70dc63fca73dc0e51e25397678980e901c23c8267bc02f2c0925be915896f168132e60018cf71cba39ec6c98e1291bb237457242ad888a0ab2325c64d0c9632e27d1c031034d2b163458ac49f2305740b48fee86971dac1a549f5823227d248dcf711f463e447d5412581ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41be2a18c38990f33146434ded80063bf468b8ded017d41b613c93bea0c71a342ff86870c021c243328ad50d053b462498efc9d8314a478246118a5218426f8cdf10005386e0018e1b0c123af2752caf51d8138ce7198e0a9cff006c55c4e5d8006100c2ff906299574e446554e598e621cec39b85ff0e5609d41848e5c9c6738cc73f4e55aa6e0f9c7524e3387ce3b026f8c5290a6235f26f4c55b02a937264d38dfd01d237a267fc1ff2759275600185ff13aa28042048a2496270c2cb554b019da2000a34ac6950e7a0e448dc8af5115e33fa57acaf516262c0267fc003080637c48138cff27c6372270bd3bb1f1537b671982571ca9363e72c965304be385a457c8af1b1d35d66f68d751c0134fe028804b1a7d3fee2ff86051ff541ae001844b089a3bd2834c52924d9419ea8a952aa0cb09dc18d4ded82da05ac6f64e59aca639626c7ce0102c2363a707c25f04b2383a513c629144d418e90e95311681417e1388350a0b307fc982500d8dae4032454c4c511512a261608a889fbb05a47ee4fa59b42080a744cfa51d113cbe3c083891e5d3e5e7cb8a9a9fbb057c0b68fdca0af2a9c3af8aeea0ab136496648d391a65a423c9d6510f25403638594390e113b46221844d1dcd333e76a8ed1199e411a730c77106a1067e730819f006d063612e818c9e470984134908693e35a84a9689f08c470f447ce8f228193087c90380c9100623a2159c6d105650a9e15390c321220abc7b540c9a01e40347a780c92021092e311824aa0a71a2c94642518e121c2c36a82508c47188c1294fcb84d23f2a818c45108a643d27cac26904c641d243dc6372d1d18e643d81690c7121ee82481651f2912eea1f84bb10f60e4a5e5c75f17953eee0b681651f753e4e0bc90069d9f49ec2794a2994523b3a7c2d03117052f2e3ad8bca89cb13945ba4ecf9d9e3e4c0b08f84a0770a4c116503989da114481c4ed582d63b5281cc44b08a644921b5c08306d540c61ac8bb6a05f0d645de43efa2860fba5bec3c107de450c3d147618ec22df2454c44524910d5628b88a8869f0d541a794ef13e52cd615c8b34a05b5a0c48c87cd07820fb47f8c2c10d051b362fc86cd150d32663ae8ff0866717e416b824306b20ef41994bbb8e922e22218cc9909022eea124c76f2cbe50542188248908332945cd8c6b198e2f3caf98840a02b0ae4141829ca017141435b84ba87df0f041f74b39a72a313c59c4ff78b02459c9124ff18ebe2ef27f6c1692bc53fa65c5835917813f8e35a87b70f252cc63ae83bb2daa2cc44884fe1a8ee1ba4058846d2dcd3f163db932a86fb11cc1be4f99850e51d218fc2df063d33367cc8ccc98130a1c1dc8fc491631d1c5f5437d916230241be4abb90a62aea261c3bb111e46fc14382c11a8e5af4261886090830b5c3b28243077a210436542b187720ac27efc4532c913f6e1ac93f49663144c5984fd1a53e1e1c3578b40915311cc45442bd857a1c22598c74f16610df61dd837d0f493f36262958a94cb24d4880468f8d121a3c38144cf899e5b02191ca65064641e412f90ac9f9347d435a82ca9f2728a47678f929f5700ec99889a29f4b096c13290909f3b0f4406b8f589c97099406d8e4a8647099c19144b98006100c25c4f9786b22a9a2c2c5850b113e3613a8234953b2a741cd83a515213dd61cc950a9ee3198c330808c9ebf117c98e4f418126026478a4387a89e0e1c1458119006d3cfe2318d989e770b7c18e4f31a5fa567a066c0cd005e18ba793c68b0d221c1a78cd1d1005a4f5265eccbd217e0f6c8614b1591162c52788c109006d3c3e20f841d0116557276ec5311f993b560b08ed49db309a4a114ed582da3f62768c16902ba3fc2764d139202614e48974e8d820a52f273dc51708e65282720c00f28e1388607b8fe2999f057c7ee41a18d5e333a098c1a102612cc616c839729152ac6598839917d92a76558839715391426357919c8743213c48083a08a071424281808c8ddb1bb47104e29a4f213c2710c6f51b9f03dc0504dcd8d121a3c38442bd8daa291415e4d098006126c2498d08832b1a3434381950e0536f60c087c89b2739ec67b810f1f49291623484650e1519ee001844f08863bba064c443098a0322005c49700150b9636488970cf624443d24249849200da146c2e305ca0a345224d5780ea353e03882c891d70ee447543c5878a2ab2463c75f118d34962c7871299d71adcb3b4abb87725b32389c71322ba1e2255acd2b156a2aec3538534999f1a9c5a04c678d42353c62742a7a5560a9c1558f6293430fcc22184288fdb21bc214432384c609a4746832320c9032610f87d522e21f043f6886f019226847bc4c3f901620343fe925b27ce04d24f0c10529bd19b633684be817f038c4f04041817e0102465c16311952ec60718e40968f038476e4ac5888e3882351c0f9291d1236351848c8923110c2484aa184ae4f6a537c15b1da129961328f9c9453058c76449e784ae45aa4cac4772d35248639e892092db014c532491b8d5257b20d2c7510349157e018855e8b8f037c2e348f58e924582465c0df199d10ce3b684328f9f1a6451447af877a0ee455047ad8e5636f2195d0c31fd60cac857407d80fa3c9a197d195043a0cba0c4c09903111b6e0718dce8cdb4bf4230902d1dd119a68f191eb1a49199eaa483d88c77) (ReplayFast.packedGroup 6 0x269c4578206823302bc00184030d26046460f8d09092607246318eb1024e0f6c083855b0efe3b2a093c9a720d6000c01f88af274e36aa08cc0af0006100c3498c2f1df50346343868d015e10e422e87070006100c3498df1024e034408c4127815e10e4042812701121804301855b087e55ac2de842d0d2a074a093d4432c2d03464d380af0006100c3498c1f092636acad18d78803702bc00184030d260a4446c8a9f0f6a1b7c34685ff0d0e006c093870726b603447008e071bfa5384294849318310346001840311b22a7c36f87b5052202bc00d812708d61a1c34687070d26260c2058e17272220ec398873d01a24164982834d03fa286c07a96a8881732ac83587310e7622bc2b08b01134e000c01f8403040e3e844088c631116078624984f2824f41ac00185ff0c02545c6e481271c0237ec6fe852907e6124c23e840a824f3724001906b092214a40b581e1024e14dc6f94127a0b24c1409381fd148e1cda248ce7307ce0fa475a84b91d2d078645781e109221faa068c0af130603423f5c0af0006100c34985ff0c023bd4739849307ce0f843f544919b92000c103880f113e41a200dc0af0006100c34982911be2006c08ccc2f1bf9006e0018403023211ac343868d153e1c1c1489067015e1a4c46c898320d61ed4248883b003524862498ef4803702bc4c1868d0c0a006c4d38cab015e260c00184030d2600fc0ea81d32c2e03d46fb85cb03fe466c49082550766010c75644919be2000c398873b0ac231cc2488ef51afa3b9c6d784931085124605789830006100c34994f31cfe269ca8995a30206362a08cd06b05222a7c36f88d9000617fc30095171b9204646fd8d5b1bfa1244249847d90ca221c27941198c0217fc46c95170522419c54f906b0f6a11f408c483b8b722ae23f5cc2118322bf460d447d815e260c3f5401b8036043c4b6847d0b951fae6e480af0006100c3498ffb10761cde001803f1a7e5124567919a8233419c057800308061a4c4c1906b0e621cec2b08e7f1b5237240578983000600fc346873b0e7a17fc300860503a604644fa8ffb013a11f42e5919b040609546c78acf0cd60cdca15429191b2176c0578e031dfe05ac001844d153e1b7c20186010c061a4c77c82910872022439b87eb1b622dde083855b27f6044a3f5c9a7015e000c30086030fd610fc29b94931baa06c46878497159330fc10347eb934e13047144737815e380c4d380031afe14b460a801b2b4636c4087811288731cc439e87370c02180c39592bf0b6a10e2148c0af1c063bfc0b58003089a269c46c8a9f0f6a00fc34686871dd61fac5bb8e1723720c9417882911e0e1c1c9ad93911c565bf47274291934e02bc2ff86012a2e39dc1f48e99097253e45648eb91c56393c14889b096ef02bc4c189a70e621cec6d88b5b0ac2524c6ea80d181a2006c6fb85ca8fd7000c0578eeb07e63be420186931dfe11346bf852d16ee30544b687eb1a9239bc6874c15815e35fc7018dd52c2e16846a44b77815e3bfc001852d089a36c45ad889a953f23642ed8a9f0c0217fc33280af0006100c3498b77182a259465dcf031df632e62948c2f8926307a60ac6010c0616b42d7843e96ef02bc00184030d262a7c30085ff0cca260c4b28e071e063bec7778b010a5205ac24983f30a6e46224b2c5ff0c023334a7689650b26163c6174b018006100ca8080af0d2618047038f031df63bbc4d3852909260fcc60d8c150816108c432888720712a7e46c80af0c0217fc3328f07197653b2527c0af1305236605788d9130627c405785bf0bea2b542828ab891b332e405785f515aa142c53886df1c462c0434685ff0d0e181454f8a4f0e0a32acb54941b11b1293e5bb8a4f1e252a7e05785f50dbe388c580868d0d0e2a7c3828cab20da4d6c46c4a9f815e2a7c2fa4cb9815e17d44c18ad509f6388c398873b1972172c29b856113e237c483386df16021a343438a9f0e0a32ac9ad8003007e382c7828f0d11b2269cb638ac92a0932e605785f515aa141400d89f11be2585c7058d4d1b0e16846ee4a9f96ee2a7a5f1c6010bfe199405780031dfe3c1c6bf852d29d92b5600189f11d8239624f8c0af1e1125be02a80590f4e29744ea8be30bfe25ba057c5a7015e1e9c02c805500ee17fc2e885cd0b9e065452e89d517c625be4b28a4891b335d4001803f0806382c7508f0d243a269c79193a88d2b00ac8e845e381fa119446c44b984fa4efa093d5371caa3992057c5cf024e12e434680af0bc6000c2ff86870c021a5467d87031e1a3bf468b8965092e41ba34ac1270d1a02bc2f185e50d0e50dc71992390c0217fc6f64127839602bc2f1868d0d0e073c09385ff0c0a506c39e832119f61c0c6de89f0824f02bc2f181cf0bca38ca057c5d312de33140da81cd15aa16a4057873d26b60c6c34a40af82f21f2409393c7015d25be66281cd15aa383c4b794f926ed25be343868d0e0e000c20185ff197225bc1f38e1a9c1f1a1c34685ff0c0219942e88708959f383c5678e129cb353b4b504cc59cb22b542e8935b20ce331272cc5d120c537b63328e591cb92b562d481cf0396174456a4c878a5a168256aca610e7a17fc3028ad528360c847524ad58006100c34685ff0d0e1804384866515aa321a662d3910006100c6628dec9c3712e400184030bfe18048138e1b1d7a)) (q (ReplayFast.packedGroup 6 0x3cacb418ce312290d8e65794a7122a223cb8785bd18b90ab64aa801b0b52169c1568cd1188632242dc8ca30da20f045c842ad92aa006c2d485a70b1616e466986c306c610c461683c12e160ab2218c6c312420d8e6108a8318e90ab636193010d0215f208cc3bf2d01006e4aa859d0232006c658859d18f2169c61882eb11fe45042dc97071925006e08c859d12aa162c156801b0b7225e4361896506c65ab4482886d08621c6c3ae961b12d910c6361890e86c71b0c4b296ad11fe4504b838bf080372ff451e8a3f00350ab61b1811912aa16742d3858b031e16e490f82ad072a2ce447f914108625c1c61244318b72487c1ca8b3911fe450448186c318ce13a42de970718ad0d8e08c89550b3a169c2c582ad0d421d1c1b1888117550d8e3a382eb120e23fc447914108620f04b528977177e26ec6378363175d10c636183c10aca10c2350cbb3294e244448088e116550ab661b8c7f0e8e26ec2de8c5e823325542d382ad02321a844be8c1d2d7216e4614497d8d5a25f42dc86ad2d7224345f9497d921a2fa2350cc0519163114325c39b1a55046615689550b4e162c325811912fa5ae453485b913a6006c5eb41198232192e15685a70b16272c156858b139110b62dc92c518ed0ab635089550b4e162c0c785b9243e0e5458d82ad18e210b43c588ff114e4a2460e96b9185110b66458d2b18890ab635089550b4e063c90f83950b72162c1569205189e23fc8a096a30b7a046460642ad8d42255416585a7031e487c0e781cd072a21242e885cf0b7a10b43258647055a3cf47f38d830206544c0b18d2b27c51a864e786828cfb19f4175442d8d4210b46958535182510b66118c55170e1b1421649cf8b4e162c4e749c9896627224e7c9cf13aa1d1c08c88811759275608c8c1e939f323c2598c48939727a44f2801b17bd27265f78a19143a006a4bcca071406006c5f3495592aa25e44d3c5a915d9260e1d5899c92f3169c4bc497d97aa272c4e7801a92f32b4c4b7c4b3157d25b650f801a92cb1c3c3a3890f17cd25562ce8ade9237246c4684951a6e22b1a490c8d10782246e3e58917267d240e160963691b31aa43588b40915f02946d04861858232ba0c1c35103063662001c0031e5d20ee0018fc88fdb000c74847eb8006373a3dec0031c811bb600186ec851b000c14647ad8006364a197c003065d1e9e0018dd28143000c050474180062542312c0030c491406001850085d3000c174455f8006157a056c00301591cf600190188e77000c92844db8006136a09ec00302790c0e00183028e6f000ca8c411580060452398c00329551cae001945e8e0f000c9b9469b8006240a34ac00323651a4e00191868a83000c2a0468d80061a6a343c0030e8119ee35786ad163d15f616086d10a2a1e9448a8911237e223c90188610afa15ec33a8ef71fbe351a332c3c12ce5184607395e28c130fcc2144605ad722b4a301c747191d180634586910e05149645b85248bff05cc4f94561911613c2248d36926f6307a0cfd4b3033d11f621787a288d72b6c9678ac6887f029c569443997ca13a45ed442f8eba2b6a216c4e91f21102e8178b88849746bc12543db8da23e62158c7b31f890a460588f9c832b0e644bc41198b224794919870f08e21c6cb3f857a815f1d2c48d400d8896003200dc39b0561005622e89548007006c2ec8003002a0462001c01b00061a34343829107b606541ed80af0522260c00d820b00061a1c395840b087210b42948df11a1a06fc24d879b14c210ba216c2910036000c2168c1e8873191c00d820d05221cf42ff86052b3206f40e189651be25934a0d897d0f9235a45c1440b87b6000c21c8f030a52006c20584930bba3bea21cc0af07b60a444c1801b041617fc300872b0cca3f8c55c442f9d6a2b041cd858f17b110b624d8d090be6345a205c291183d0f6e00d85df13e10a4600d80af0006100c34985f30bde141456a41958be217bc0ca87031da20a420cac6010bfe199400d85f10bde11a40ca41278c122902068c7ed0f81006e00d80d10baa005605780030bfe1cac09380150a0a277c50a859308123f8c5264015824e1e9c02c805700aa000c398868d1b4a0054a7685291c9a350200ac67b002a000c01f8f031b6a1844777412794ba1e9c02c805700aa02bc3008f071c9e3bac5ad8a2681a3006c3d3868d0d0e034438185d7023302bc00184030d261e9c02c867b00aa005402b803f14ba27545ad89df0926369477a8ee30c2236aa068c01b015e000c201869312de015400a87a700b2015c024803f01a2046409384931b4a37f46d5815d1f41046602980591bee02bc00184030d261e9c77d8d4b09261ef44e4401b815e006c3d685db003602bc3d685d7015e000c2018693003618042ff872b1fc61994343879b023232ec057800308061a4ca7681270a52248208cc0af0006100c34986010bfe199477c8f0717c6049c24b81c91a1d006e08c85d500350a46b5081278c0217fc2a18c390df630f208cc1270d1a1a1c00d85d70e060464057800308061a4c52789652d41049e00d868d0bfe1a1c3008cfb085e199208cc01b01a302bc2eb8f08803723642ed8291153e1b7c057800308061a4c00d84390112117406883db0232380465c8dfc823300548358003023214a477a812709263b3a1edc439011218043018b76824f) (q (ReplayFast.packedGroup 6 0x39ca49955b0eca14dc082815d20962034432880b100e1fa42b18e811cfa50bc04c93b5219214ec0c386d3050e130422d9313086e226444a82db218e0fc446b88ef0926112c305840c825b0c94096820121860cac1988181212209bc1b94001a07e057486885d52196412c40588072036039caad896f1e662044026812d031200047b58547240e095421285bd0aa716bc56f4425864a4f4c10095a70655045686890cd0a52431c08a8feb219a434429b85b50b72069c86585f508a2154c0d490c92036041402287ff1006496c2128f6b2d324f4c0478f3307f656ea08ace83020e05bc8dc800f0b72385c16f81148aa7177486584510ab63fac29b90d10b123e9c0d485532036431c440c52912bd1626295889a8aa7115c2ee90cb08a2156c7f58161009a016429b81a92036041402287fd037a3cb479982552889069e2dc85b50b5a14dc8688e830bba40fc0b5858900ce115422389a7040e434c8648feb101601641fa85590aa611f4a4987fd200213543098fa7203604e484880ad02120c9419681a7215e26647c945898bba40fc86888811e664f4c2c48f6b1f4e0364a9e48818bba40fc0b590d101be25044408207203620347ff925b1ed607a42448f3115c1162674181b127a6406c7b580d929263fac70b810702de468caa989ba87ef117c86889d31e6612b40d8901b12ba4324223853912be30ac2c9858d263a0fdcacf858925fa325a4e9c16b01be2504103901b1016203c7ff87e9113e3dacad584c126262b148644941a1a205ac06f8207101a250486387f310161ff401c8fd527c63e9c24489d31fd60414a4994bd0a6e257486449d39d06385c083816f134e27542aa855d13a527560b7810702d6081c407905902a2430c0fe821f1ed6466c15790911dc242bc7a58e3f16c2434a4a0c44d0a5225024e9c7bd0255273e85f82f105fa3e3483949cb8912125c5b090c68a8f1144222844b219a432486384e30a8e4c4a4e4c0e701be03648658f331cbe3daa4ddc7bd2371269e2268447218e43244c2c3f527d525f6741816b02d205740b190cd215e3fac7d387299942041c9828341066a1ca42a2868692f301cc04380891e5925de0ad810119e6047c12a87fb1de6229493690c692633da47b08f691ead0d8e35783628f5b46e43d681d2924b2494494892d0f2224c24b9c0f5291d25be24c93e292db14ac2b4494f820a1e6e04c81868ec73dd469343ff858a0ffa395cf63065a3d3a38ac72b235100762d88cf70b6e0072324c64917fd1c460808531023d0a76357892f28ce0a7233bc2b90e320e9cb0e460daa1e5b022e3c48d0b8d150e1cd82870c1a1c4438a8975157514868e38676834b1a941628831111e0692265c0d901ce132a288c5110ec62eb417387630b5222f4615875d12da0f048f18915111e20c458e8d130c8e150c3b78521001e2dbcab28c3a8a430ebc3bd879b0d0a1a2c2908391032618f49bf86868493597c02c82488a2330ac4b687632b8e25bc28885130a2e25cc5b79567129e168c58c497385c25a2c60b496f98561d744b683c123c6244c3b1896f16de16a41d6818f157d25be16b87751936559c5a046678cce0e3a4b6c7630d0625962d483af2d891d8e5ed89650ec635b4341496597b625941e08c2b163a1d748f189190f9a24444278915111e20c44ee85c692cb30ac3ae83c123c624544478d131639171e36186a507320a140ca82c5265225cc1f586e907da098422981690b8d1d8e5b78c2b072e1d74247415782ae04443b1492f8d5e1e1a0d2c973044a0692430c4a701c61e16a878f328c9713d434585a72c12090406092550b7a2612251c4ab09461a32212c0dd098a109223ec161020223a429593e8855b218415693510b3a169c56f8aaf157e192c56942ad8b16169c2ce892f074e25941e0847d1222240415691e5112e307a156c421055a1e124b2c603167e329c9698c48925f169c2c5849111fe4504577842f2d05248698281d0921f2b2c571906115ad240e397834c885b218421685a92ba92386007916e90c310b42df8ad30b4e167421685bf12de2b7a3b1cca1292e0c72350d1e9283657bc18d4333885a16a4aea801b085a0ccc47085bf0b6e169c35083cf074a218455b46a1879e2dec9698b66866723842df85a70ec616ec2e787b50b6e169c199941d156a12cc1d283a715ed0cce1e784b30a2a1dcc55e8a930d420cca470c59d2c65231e335870290c34d345664763954634ac1d283a715e51a863b28763184d10b62d4842d19a610b42d48c8d0d4210b44d346a1885a16a45e7842d0b52162c35085bd0a2a231c63546a1885a16742bec5a9196510b62be88610c06169c61186ad0b161e1435088ff114e10b456b488181be37ca430c57d0d42169c43084b3158521862be86a10b4e16f433d471b81fa48d44d982c88cf719ec636836316a51a862be86818b3a32d22bec3c10afa169c2c586a10d022cbc38c8c1e8d431d7c35046818e8e1a04350cb090e322eb2340c6d1125e59cc58e457d8b16169c2ce8421186624bc5e04565925e13a6388914c86c70e9c29a42ad8d5e1ab458c401b92aa16fc2ce85a70b52006c1b182ad196e2fec6578c35091a2cf2218cc2d2e1630421b1c01b0b3a16a495689550b4e063c1568cb7195e30d43618363178656542dc83c9243e0a044308c97039e0b2c1e0875d1cc6) (ReplayFast.packedGroup 6 0x430c7b58e472b4a4c4c157803507e2431c84884930282112c206887b09e6193c8694121898205d40a893d3006656947234115801a042c81f90d12196412c40587e912de3ccc07380011fd64ed47b581fd2a1d042e0c4809780023fac04b8fa7021606a480d8563001a434455485dd0a6e04548658451037a15a4799889d09320fec090410b812e3e9c2b1800d00023fac81f85f51392269c0858537022a37ca085c0011fd6025c7d38e1702de041c982877f03fa430c7b582af21220cf403e409f88ce366204bc563001a43440008feb0a56042c0b98097207e17d44e489a72a2654f4081809e812f00047f5810b02e60034868852b00763a0c2ee81e70c4a432c228809720363f5408195590fe614dca4e815500620cf4848804f10c21f5c69c825721a6264c83940978bba432c0008feb03ce042c00690d10a562ee404b85b5030d042e00690d10a5642bc0858fd5203604cc0964187880a129a099c12305f206b485f409780023fac535853703ba05c4087800d21a2177408985b5219610147238b270932025a096c00d21a214ac2b180011fd640fc2fa89c9134e081c575880e821700047f587f3101a042c81f89c9040d042e857810b1e660034868852b0ff6229410d90d30fee20740008feb02e203cc096813308ce28b46cc825504ee4244839804f05f65534a9f8607218e12b420c4133825a00047f58171215e042c799800d21a214ac3fd88a50436434c3fb888b00763a0c865845103ce25b429b8a6b293a055480d80330266087c9038e891c7e0d144a683490d2904ce0008feb03ce003486893d3064e070c26090c9217e13b40288e9d1f56122486394691c7d04b60858f3300023fac2ee90cb094e079ca87410b8fe62034085813301be04b2099c207025b177481f410b8ff622943fb87e30ac6003486880011fd6432c2fa8451093205c44b68cdb013f14dc208400d8b52003481f85e90bca06bc10581c50382071c8668f331f4e0fec0b3901b020642fc799809f0fea58944d182f1215e2a74a2789ce813f1f844048762801b0814006897d013e406c0dc81bb1e66037c103880d24b6042c7b5809103d202cc3a1801b0b9e432c4e5870a8217003404f901b00023fac05293a326f2034e2da80d2813f00342d4859d0b4e027c5408a85151a12cc53e409f830a00342d480011fd6015404f8fa70cba0734083816f19424c148dc90bf23460b7c508893a813f169c085800d12fa16a404f948c8217037c06c8f3327363daa04fc103040e202c403809f1e66073c9cd90bf1ed60e743cd409f840e202c403810305e2046c0c282050162024c09681d0801b16a40008feb001a07bc80d809f1f4e058c081810b039e3ccc06f8132825b061c1bb83b2821700047f5800d03f632f204fc0011fd600340fd81cd19790036006901b013e042c0e581cd0b9a139c7998205219a006c0b5965d0e164f8c4e58742813f3dac006901b01b208142d38fa71e4a058c103880b0fd24ed42e790cb1c8e570c2e696fa801b00047f581bb03e232f2000c00d0002027c085c5cf2195027e04f800d0002072c799809f001a40fc073815d040e202c40687fd24b6042cae080b5218e1224ae190c9001a00040da85cd20363a34866410b801a000404981b52035027e006903f01ce00040ae8fa7040e202c3fe9523064a10b2006c5d30bba04b47d3800d07f6069a006c5dd013e43442ec90cd025a3e9c865901b001a432408581bd1e66024c05a87e1113e2b12085c499034d00362ee809f21a21764866812d1f4e003408590c72196114480d810524e2115c1fa90cd08a2406c08a95c32a9e10dc2448f6b09825922085d0cb08a2220480d400da19611440b0901b0a6e14e486481bd1e660fec0498499016a1f743f387e9111a042c27684f3218e13042948c9d001a0fc4aaa90d283ef022c12a843707e22f120d3c1bd1e6504b686881a7013e406c868815b020a1774865811f0fe21fdc3f487e30bb2433422893ff0a6e14e4864810b218e124c66d8f3301e60c9c253897912ed042eaa093131ed6129c085409f813e06a47d3409f8ba643442ee90cb025a3dac0fb815b0202027a096c1f70bba432c0d584051e6613040d483fb1f4e056c080812d2192111419581af21a10cae24c84ed2b7e047a096c1ab080a137c09690c708ae17740d784072b8507de0d48fa7035e43440d3c52b03131764866412d880606a409696fb0bca3fca096c1a91f4e04040ad85dd219604b40d58f331c3e174c868412d898210147b585d321a2027e04b93f30d81025e0d58f328003434481f80010baa025c86690c7034e25741fb90c91f4e14e423e4001800217d204bd03f02ba43442ea90cd0a52025c7b580d9040e203c44f926c812f1754866903f1ffe136480d894128323cca04ac0a52821000681f815d21a2432c825880b101a1ff492d87f30002406c04a8f6b0d823ccc0d881b71f4e42fc08080132a46549417882fd064a42bc839818114ed02560ae90d120962044445880d1166496c0738e811cfa07dc2a3812d27a63ccc24c8bb1187e02d4a2884f30a6e025c04a809f0d8a1a941b7920d0b96244447f857503364b3c2ca85972b722aca096c54703ee0574868904b1022222c07384c109da12643c24001a07e057486890cb01ce06144b7955b00023ccc2bc857703123dac096950e8313)))) (q (q (ReplayFast.packedGroup 6 0xae414182b3244a19da168c5b315350afe1e78786852b1e742d3849f13121a0c3dc829705222d7c5c583af14a90a4657f85a7093e1edc3d98683173a0a5c5af83af0b4e1dec9a9819917061cb43978b8f0a2a0a4414a8b750c9612f448e8b9285232e3c24f85a715fe0a5c5af87772c120a445ba42978d861a94162828529ea0e640ca88e51fc10a565c7877501622bfc0ca8b5f2d162e2c28a829188e61d5445689150b024cfc0c28a7e849b0b14108c2cb00010736af283d4838f099413486e683771dc447982e8834f1c542a8933a83173d143c341898d860eec2e391f8826f0ae4141829c822b043c999410b8c3225643f640b9820e054c41f8114802f005c7b981371ede02e45898f48817301547a781371ede01cc03a80b9064a49641788374817304dc7b7807300ea0dca00bc189073606241d3810b002e3d6405c81c51f0206f47a481ab00b23dec02a8f4f00e601c403a80770622252c24492f310860b247bc800105823b1c82989608313005c7ac80b9037a3d2402a8f4f021607148eb8f81035601647bd807300e201d403b83110912210c7bc8ec70312271497982c920a62d3400041898732005c7ac80b9021607148eb896a8217005c7ac80b9037a3d2402b8f6300aa3d3c01380750216062c17c410b802e3d6405c81bd1e920e5409b8f6f00e601c4013807500ee3e341888f5d23e20bf41d3898a8173042cb558f15002e3d6408581c11f0202e47bc849b03523d447a081371ede015c7b182f1061e0ec47ae40b9802e3d6408581a91ea23d0478a81371ede015c7b1802900ee0624178830f1eba105c14b848901710626b55810b9e2a0e5409b8f6f00b23dec02b8f6300aa3d3c03980271e9206247ae810b034e3f047fc916d1f0618a453b864313020e9452d41a7805201dc20d8f4900aa3d3c17880130fee22dc02b8f6303123d740ad80171eb201647bd8075043e181c30c8f8304ba18a42248ce70ca2000436f970c821701547a780571ec63c540c48f5d002e3d6402c8f7b00e2009c03a8f7908860fcc08582f1001e004c0d387f7052a21a411b80010c0e103416984971a7a187425b8f7c821701547a780571ec606247ae810b1f81069e02c8f7b1ef2110c02a8f4f02b63c5400987f70ff61f8c45289310bde3dfc29c852d0ad5062614b818a82173de402a8f4f02b6040400b8f5900b23dec30380bb0a6214b47c085e51efd02ee736811e802f009c03a801705f2005c02a8f4f02ba01647bd80571ec601cc03a803d04ae02ec7bc810b2d563d240c487f71d8e250c7be410b80ae3d8c00b80551e9e3c5414b818b042102ee02b8f6304ae00f402a8f4f02ba01647bd821f088602ec78a83d1052e44fc3e8818b0936496c7a48f812a1a06d47a840bb81763d2400b96aa8177015c7b18257007a01547a7815d00b23dec039807100ea01dc0c487f70622250c244810b1ef9005e02c8f7b00aa3d3c039807100ea01dc05d8f49002e0f447a68ec7034e0c42085c4af0215069e24484af1ef2042e4218f80802f0bc402a8f4f01763d2400987f710d200ec0ae80591ef6015c7b1807300e200a403a8077031a3e0c00b8f5d02164fc47bc83f30376181c297840d034e12247be8311092e3c520ddc02700ea08da085c0591ef600a422182be802f0bc402a8f4f01763d2400987f7103a00ec0ae80591ef6015c7b1807300ea087c12b8213172a08bc4a192071e2a181c7be8443002e3de205dc2f100aa3d3c0ae81371ede01647bd80571ec600a403b830f1eba06ec0858f15052e2e544d8881b08861f847bc835d0175042e0dd80571ec604dc7b7830f1eba095c01e80551e9e057402c8f7b0052087c0e38f7d2882042a0e3c4452335042e0858f78837703946ab8000826f015c02a8f4f0e5609341688137038e3d2209bc2f71e2a00e412680591ef601cc014807500ee04dc7ac82910376112422184451f063de47be841727e2579c2448f5d0c0e25c40e641bb849a015c02a8f631e9e057c0dd810507ca3d440d98f72826f3c54126805700aa1cac7b1825b1e9e057c10f81a91ea2041409b87fd0bba17647be8f7f08a2511217bc1bd03920bdc7ac42d1804e01d417882d105f308d47ae42f787ca3dca168c24d00aa3d3c17d82f71e923dcc0df81c903663d641e894931ea10afe9f88f78849b01547a780591ef614e47bf853725a90846b558f48839b015c7b180551e9e01c403a872b039a3d24b5582f12a9a206c3f08b4703e30b4400041cd85f6071e15f8a6e8377096c1968cde834f14b42988f7f0bc23e020c4c2fd0025061e18794b682a3013c977414182f64c1465081072372468c2a287bc826750c44f0412d865a04860ae93c2821b0844126410b80a200fc221919a812f05acb5b400d87825962000c0011fd6025c09090cd02ce3e9c083816d215e05ac81f810b02b20034095820b037e475c182810d217e0e3449d4121812e00047f58e830bb240fc0b48163215e3e9c0838121012e176481f8169215e00047f581631f4e041c74391b9061632f2085c12d021640fa096c0011fd6025c0f9897c8243154408ac5450e6d042e04b80011fd606a47d381672aee433204bc0011fd6025c866810b2aee406a085c097219a1754006810b207e025c86690d100023fac86580e712de412c2a58f33101a2044432888b022a130409081ff03fa) (q (ReplayFast.packedGroup 6 0x49c0dd82130776459451d82bb13f5084e4db8e7b135d049e49c85b9031e06442de80170bb6049c2c5818500925b7497e8213078208d44f789b712fe47544ad423590aa08d44d782bb86aa5b5211ad38126522512109ca21136a27b44bd8957144a11cc36782d9072e17dc3558380837726d48b28a2e824f0f440c28049037624b42de818f0b7227bc4db8a2107761c8409341bb842624e202cc05900aa20b41da83bf0376248a109c0170b9e176c2de81f9031e16e4024821300920eec88c4213935e5c2c4da4127a652256a024c04914e9026e84f832d21b901de2c8858f13a101d602c80551d91005e1ba801700e307c4038807505a6258415c800080af5ae451a40498b7e24e2014c2c10001009e15d8000802f0dd41fb801707e201640298411078227fa00bc375024e005c84b876b25be015c52b933d1349005e53a83f7024e1b7c1ba80590052014c03b8017222a444c22280271f860f6c244836f082e4442013c02705e2049c1ba911500b2444c2228053002e037402a900907ee1b7c00985610fed009e0938375222a01648898053002e037402b90a300aa402404d83f70dbe0124013807504265074b558fc30076056c1fd88a904ae08d483f43fb80b2444c2228053002e037436f92410d5a015480487f50026052c3a485932436295a1edc0dd09de221444387e924b64ed40f4902b03623ce2109cfc120fe015c8518257007a01648898053002e015480482132d563f0a1b7c493092e44640e58f38842703740ad914481370fdc09386df06ea01cc02c805700920094014805300aa01dc00b836f0d6a1e541fd83db02563f0420d8f9b080e402488a90a322263f0c83f911101ba1114080815b0426095c1f987d700de1f4445487bf10f2122c20484950136109ca098a50880f0dbc1fd83c1080d0dbe1b789fa882321c436c8d570e11101e039807100ea01dc1de83b91352271cafc893e87ef049c1ba83f700a6005c02c82af222a131488943fb8d6a0f6c1fd440585061b321fdc07500ee4b7c3358d1e87ef014c00b805900ae429426290a6824f049c53a837507e301d403b92df1a9e4032093c375024e0dbe3e2805300b25b0423f836f14da285451c84b313bd0dce4f18a3b11a2285a1b7c05300b2133c36c887100ae01d403b83db0cd619143939308824f0dcc4fc83750d6a1e541ed8fc100ee00a420d802500e604ac029801700b2015c0248055024e03742628e45201e429488f908302b6040422582570fae14c42d4912e824f0dbc09343db8f2a009c01492fd0ea216aca584127805201dc20d8fc12246049c842436f80a6005c039805900ea01dc1b786d511ce0dc42b983b107e244ca093c059225a014c00b805700ea01dc335913707b6049a1b9c37313f10fc602c805700aa44b480890a70a72266a1edc4c50c52429a1b9c37507b60fc43678053002e01cc02c8075076229b41fb8a5706de0dca1fbca490e8a1a9c039807500ee189c3ad866b0e1657bc47b89c3079224e21edc375283a0f6c52b43f186ea014c02c893903da4c1c038807507d20b2400043db876a0dd4029801700e201d41ed82c90c8e0004154862c87b701c403a82c90e150ec687884c521d906ee01180290dfa06ea1bac3db06ea1a0c3db8a6c86eb0f6c1ba83b122c6245444785d114da0fc43f78969292229221f8c6df0c4e009c03a80c707ee292435c83f087ef573c4b443f18ea256d21f2c5af13f10f6e1d8837507b6458c488889714290f6e51c83d18b6624e21d8c0a714290dd61ba83b100b2015c52b96b30cb2191c4fc85af0b7a1f1449243b186ea295c96f8a750ba2016402b83d113f229b434186dd0d860ec432043d1a5be48a21baca5725be174402c805714ea1b3c1ba8a6d0f6e1a0c1d886430c822694342835312d20f1eab380c687631a0c03a80770c8e19bc45e896913860e76a7a88e51a250dd696f8a7500b2015c3c187b906de5acc4d28659077e1d7c52487452ce625a21b7c05900ae1b549eb41f18dbe01c403a82c103e10d7e36785088663075cb5a81da86570b2c5a7800086231964b08430586b2031a17ec0f701850be68548b5c85ef42a406342e988aa599a168cff104210afe4a68686818f2a6c15f8b9b018e2d7c3bc82910b6616a45c592fd171e2bfc2fb86ab050a16e42de85bf17122dd45ce847307761b3c8a596d4857f0bdc15f9230852b0ebcb64429195fe0ba434182910f6a2e72148c2e90d060d7c54d829516de0b445c5859105f21ac4238829116be489c5ab875f078e159217cc29516de0b445c582f90e322e6a17cc291075e2d7a14ac2f9052a2e7217cc2e90f6a1a0a174ca9b05d20be435286df05222d7c9138b5705061b1c15d82fd173a120448a8b9d05a22e2c14a87b905962dbc2d48e75150d0bf6174829116be0aec9138b570dbe1ecc1e68b9b05960e9c1de90b085d31b7c1488b5f075e0ba43dc42f98dbe0ba41688b8b0f720c1416891c917150a461688b8b05fa0a448e48b6e85230be45cd82d105222e2a17ec2f917360b445c582fd060b0a445b742fd85f22e6c3d98b9d0f6e1a0c36182d1171611c49808b890b722a6a17cc39b05a22e2c1748b9d052a2dbc23886ad07b50ba63ce80a717050a56174829515fd0ba617482f785a22e2a174c7b717360afe57f86af074e0afc357890711fe20c48df91410782) (ReplayFast.packedGroup 6 0x33f4049813b081236740b081051d661eec3ee80b5093217bc75744099942041c6b881e31d4634d497882ab1cb504ee0de8cfd012601ac031806902b20c3c0878e1910361f8405982932bde396a087c5fd0bee043a035c06300d217f42fc832500d63acc0b3816102da35ac6ce8e850352041c19e83411b8e38f4122882524b604ea087c2f1061e043a09dccd7038206f475b8cfd012602d4462848909323a9c7578f5f0e6d01ae0358d9d02b635ac192806300c201742fe85fb038206a40de8eb71b8e33f408280930f7600643ee8803118a04ec753853708f50e7e0498301837a33f216cc099056b06a46e3410f845e3862035c20b064a018402e80690bfa17ec2fc82b51a6a01ac07f810f020e371c6b5809902ca1efc7428825067a091471e406b864a01ac034815919ae17f42fd85f9293a515c8d185370a8a3aac3de842910ee209c12282d8856b01ac034815919ae17ec2fc80ed18ca5274a2b91a30a6e151475587bd085221dc41382b505b338f419e8e85237205946b542b58bfa17e41228325019600ac8d442b185e20d9209bc13719050a462c6852124250856295814a833f0eec14283992d1906760ce819e8317181c03f818b0d6e14142d3821508ea582412092550b7a183210ac07f031604dc1488215014e14142d386b7096a03046e682cf0d1d08560c5807f026e0a4420182150f6e47c41ca86b7052a02c42fb877705622de45818b6308e61aac14286d3057251fa158c2b116a5085610a858f173e2d54158c8c322a5085610a8b9f16f20d8c5814215814e145430388bf042a14cc2b1830d04162bc46838a8e852301fc2d3818b026e181c053898e842b2244436927d120a454cb7a89db16a9062e09b80a7065504de3038575042a04dc5f78b870e9a1a9c1cf82d90772062a09bcb870aea0a446488b33075208a43a68136851f0064a884215851e324203fc215056a01fc58f884d17bd01fe30382b5056201fa15ac2b5189102be114858d141a26b4460818510fe224c05742b5842a15d41588b33052232442c89349120e20c4ab242b196a608544618a0c851f11dc03f421596e21aa45c3858d081211c44c689910bee23443c883012e2222b445587cb0c8e098c22a887d10da242424e937d056a139c07181670fa2206410a8a870dc21afc5cc822b14ce2e7a115c2b10d6a1c0a10ac215051e08aa243c28505b21024506882f0e7e22e41ee958888ff1d7c7ed447788fe11dc0c784868523121c23f829109161bdc645448b9a8a11fa243c47f1a8a0a44568447f852211fc4b28c8b15a22e04afc8b2d0da22ed41d1914888ff0a441d786830f6223b4ab483cd1f0a0db454b962715010a4614895c7190111de9c585d107590a461488c8f0f660be2148cc7b165e0a4423886c30d3e17dc3bb82830b910e3e1458197071d101e35a883b080e1c2221bc3bb155d109619b8c6880ef0b9c3838351042e01da20dc7710f790be636f82c104210a4660f82912dc6031cb18841a8523307c148841b084a169435e829705f110968548afa88370f045f58397091e55c4ac892430b6a24649128c508523169435e8dc505222cbcab38bb72bf22b4a20cd6d30be9008636a850b00410e76361839c882b414c1f892e28273057492f813888231a44345840781e21a6a1fdc17506a9093636f824c802f005c3d6419f802e067a1fbc0170bc50fc600b8e2487cb005c25d4387802e0e1a1edc0171ee10f4600b85848263005c09843bf802e5aa2146c01705190e0600b8a2286eb005c7964373802e35921b7c01719dd0d5600b89cc8623005c4a3411d802e047205bc017016d0aee00b8af8846b005c5254221802e168a109c017148507c600b8a368377005c28341a3802e28ca09ec017146104be00b87ce8257005c1104127802e160a056c017025d02ae00b851a811b005c5054077802e27f203ac01713ed01ce00b88e280e3005c28f4037802e00da02cc017011901563da805480af3f7476a904680ab0eac00b82e100b2015485e86d70ed2003c508877d23d21a4c9ba80572bde191468d8f2880b31b5cb744055802e0b8436b93750d6e0154a278391049647a435086992bde0c4418d82730592140ca57833f0e05015600b805505c2003c35b86d70efa0e240d1868d08ee015c3b3917f027a148a02bc77d0dae1adc1c4868d08ee02b41709375002e1adc8f495ef063a0c6c0848273006e0b242818233010a231a02ac2e10dae4dd484b87c7270a170ca598733015616ec00b86a123d21054af7843d063a265478840538b1e2a92024c6d70d19009636186168047121c3984017802e049c0128057004628bc500804900a601542ee892b0b66080c2de8a21076a27b4367970480af008c02480170bb617542dc85cf0b6a16b4494892d124e24f423986c90b1e3c2c02c40258092009496789111202480c00b85d50bb6173c03a80730b66008c02b837300ee282417589d880af01cc01185b30092005c2828071141e015c5314071802e176c0f84023802e17742e785db0046141403840738092009496789111202005c2ed85cf0bba130429b81270f3a172c039893d1806008a039c9290e8e4c6448f402587ca005c2ed85dd0baa173c4fc84f50b7a008c55c80748047049c00b8073004a008cb6e812b05fa074a0c8c6bd052d049e0c28049127216f40c8818f0b72))) (q (ReplayFast.packedGroup 6 0x1fcc9038361024505962168eb6817302e469a804b00163e2c6b5803b00d637bc757811d1d66114407380151d0a0174a25805d1e961f5475d826104b638640a3cdd91c7902e60a38cfd00d637bc00a8e85013a267c05c414780163e2c0358eaf0162051c69a8165244207420b2cf8b1aed051e6f7800b1f1635ac46584c1098a4c4c75541438bfa17ec0a980ff0f76152208ec17508c213f203ac227029901ae00a8e85001601ac7598461023a01d40b28ebb1f9609cc71e8e1900c64cec0f281e302863a8a031c03d0bf217dc03181411c6e21da035c0f902e200547428eaf00ba11440358f8700b238f412a827b04e6013c75d8e19021e00f446a88b500de132406e8cfd106a34d2035c45102e2002c2fd85f908c6115c75d8eab021e233443784290a6e2d2200ac00b02e657ba005c0151c7a051c0b983391d4601ac753800b04aa097412c8ebb1cb602b40778143855e34d2005c1431ad600ec0358ea7028e05cc00a8e3d009e002c759832500ba17f42fd85f9048a20a4411882710f2059c13a822f1cb60afc7578451288a1f4c67e80d501ce03747798def1a6a3aac0f193d30982109a15fc45f01fa010a117c14702ce09d419285fd0bf2005471e82451046050c6b5803b00d63a9c19c8ea3009e002c759805d27623abc22f8a2d07c237ba0b3c3250bfa17e400a8e3d048a209440c806b1d4e051c0b9800b1d6617dc70c89e702ce114422a8eaf1d7604ac13e8e5b1d8e0a4c67e41dd9032496c2fb80bd2b8633f4244801082cf0c942fe85f9002a38f41228825103217dc70c89e7028e0cd40a18321105223544138d6b007601ac7538173009e01743e980d506de3aec32882c72cde396a0a1c147002a38f419285fd0bf217dc08391b9287a0bc470c825727c101ae0a380151c7a01ac6b581070286095ca1e8e1880d7002c759844d028e0ce475180151c7a0c9402e85fd0bf214b4042886b10b2209c3fd824504b20abc72d8d3501de4c340354147802a38f40058eb3064a17f42fc8e8504b609144128865028e35ac0b38ea7034f113404241679d0a005471e825b064a17f42fc8245104a20640a38d6b029a386479d800b1d6620a446a810f1b3e3aea0a6c5fd0bee0bec117414780163acc74283250bfa17e400a8e3d04b6091441488d5021e3aec66b81431d4e46e4085c46318d2042c13b8619068d050e19285fd0bf2005471e8245104a2194411804f00163acc02e85fb0bee00fc22687c1081e14a475b81c1039637bc09dc0df19f9043e2fc85f704d211543294015867a3a141a1800b1d660c9402e85f90bee005475d826908aa194c46a884b06ca0bc48dc8d6b05f623f470c40858bf617dc296840e802b0d14751833d1d0a059c09d814d028e04ac75780150aae3aac04280dd01c6043a00ac00b1d6604ec0a3812b1d5e114429b801504e20d14751833d1d0a0d241a18cd70bfa17ec2fc85f708361a1c8dc894d1ad6386417d822f102e21bc2148eab07be27ac07c8dee827700541a28ea3067a3a141a4834300163acc66b85fd0bee04ec34387bd129a46e470c8d6b05f608bc40e87f707be37bc75f8a6b1b8e17ac7ea8eb682770d241a18cd70e5a04ec0428eab08ba254a09dc34919ae04ec75780e701ba37bc69a81e30f4d04ee06a827108ce28b404f8def0286037c06c810f99fa543c69a408580163acc2238051002a0cf4742805d0bfa17dc0428ea71bb231a470c91b9007a35ac3e882fb1f1102160058eb3088e0144192805d0bf617dc01f953f00de211c42c840f0a5a0d945b98d6a802b09c419e8e8506920d0c66b8065021e09841328e191cb6085c6ec8ea70aaa005475588fd046e05bc09d80850cc20b3209dc5fb0bee04ac79080591d5e34d407a84c519fa125c6f2400b82ea002c09d8e3d067a3a1408782690a8a574475d413b8016335c12d825704ba04ec7428e191d761dc42a2854f066a11a4280413b84b6097474295d31d75002e2a5800b1bde0c942fe85f9027638f41228823101605d402e904b26c63aba005c54b064a17f42fc813b1c7a0914412804f001635ac01d85fb14d6371c08187bf011e0264a2d8d34827704ec6f785f11d7d059e1ee8e5a82cb09b403a41418a9e3aac028805d00c61124a2e413b868a3a8c19e83df1d09045607380e51d5e396c1368354821f335c12d826904c238f475d8e1906860d2415f406ba7da371a031c5fb0bf214dc2a78eab089210a2005c00b00d637bc66b820b0281002e0318e8502ea335c12a826504b609a41308e5b1c7a3aec70c835506860d248dc810b08d21fb47578ea700b236e42a280f51a6a005467e800b1d5501ae8dc80631d0a0c942fe85f900d6208c1228e3d068a02e61ef8ea280d7018c6348e8502ea017440583e91cb609cc1aa8069a0963aba031c17500ba335c394833d029a46e471e847b06ce0c3c02795471d4e296470c95d326c600fc12b820b1d5e3edc6f7405d8bfa17e4034805d1bde058c0b4815d1ad63a146ce8063064a0cf48dc8e3d27be043a031c05d1bde05746ce81631ad605a4742816b1d66056466b80b880bb01ac02e80611b3a056c0d48d6a80c3077408a405d80ba3a140b6816502be3acc6b58b171b3901766e3805d1ad6056c6ce81671d6601ac66b8061001e082c0d3406180d60db202ec06b00c6018402e81590bfa17ec0e081bd1d6e) (q (ReplayFast.packedGroup 6 0x400401a887a80cb1ff40324075801636742fe85f902f60aec6cc8e85195a38f2032c00b1b3a548c009832505e20d649548e8480c700c42278ebb08963abc2268eb310b21fec0058d9d00ba04ac0bd8d6b0e22178475b4031806237bc43187fd001636740318eb300ca35ac0bd807501ca039c08a80851cb63abc71e8dc707ee04b4742407580ca35ac01f885900c63acc0058d9d009a0174037825500ea396c132825f1d0a386418791c480eb002c6ce804d00ba216401f806f04aa018c75980651ad605ec0188def10c61ff443788650bf617e41aa8eaf00ea34d40778db914b211a47558ebb084e34e413184c11c7a38647fe92d11b8e0c94090407580c63acc0328d6b02f6219c3f0886310de00fc05c8eab00ea03d45ee8cfc817317ec2fc80ea80cb00c46f780631d6621944068065017103ae262842680cb00c46f788590ff621ac40f800b1b3a017403280e501be039c72d8cfd1d5e0fdc00987111d0a0bc475b814d095e3c6470c40b9801650ec6ce4063806237bc42c87fb001636740318d6b020214b4a3640a38a722682042c0df00f306c467e4063807e218c0188def00c6371c0188def10ca20340058d9d036226e467e40638ffa002c6ce804d0bfa17ec4f081050a721eec755808f0132024c69a8cfd09c603ac067403190c600fc03185d91d6614b40188d6a80eb2164435800b1b3a013402e85f90bee116c52c825500de03740748d351cb63c8471b8eba80d3002c6ce85f9089a112c22784431d663abc75d8eab02fe03ec04f83f1249e38f47428aa11c31018e42c87fb00163674031814b1ad5018e431803f0063002c6ce804d0bfa17ec0de81a919fa371c00ac093020a1eea005c03102e20054753800b0bf2079c6f48ca127261d647558d6b0a6e3acc22386092ae60212018c03100c607cc6e34063802a3a9c0318eb3006237bc00581fd1a6a321c70b8d6a80c700c46f780151d4e00fc005805d02ea152c7548dc703fa34d402580d90132050a030c5ed1d7d00c66f780151d4e002c02e85f9194200c475995512676153c29b8eab0886182443781d5101617840344031801632846b580151d4e0174226852d010a219442c889d0ff615a405185372442371a00ac00b00ea32840318eaf002a396c2fc85f7017205c49c9933300c222dc40e80311d76099c22986e30ca100c60158031006635ac66b80791d0a0e04132814d1ff23862030c075001602e4999802b006200cc9c9817100c2371c6508d6b19ae1fdc0918ebb00f23a141c08ff90542386203cc51d200e01e4181876d067d048e3fb8075001602e49c980611b8e32846b5803b002a396c0318eaf01d2099c0a08eb31faa044675b85eb1d7d02e60308dc7001601d46508d6b002a396c6f780b90fee2f241f482f106da3a1205cc07500161d6443a800b00ea37bc0318eaf002a396c2fd85f91d66114405c8eab07d210a47428537292d02e60318eaf1d66114440e88b7111601840058075194235ac00a8e5b01d202e429b9313292e130474284f104ca043c0a686df1d76501470c40b99d6635ac6e395591d6e570c25881d080c3002c03a8ca11ad600ec00a8e5b00c63abc074805d00c24bdcaa892211bde3a14759853704ca11440b288a31142207c45a8943240e05340878eab009e386475d8e3d042e515203ac0151cb6079c05c406380c61754759406388be005472d80631bde01d4088812302e6036a068c5fb0bf2111c06841238016328402c91cf01ee074205cc0b91bdd04460318def002a396c05cc1ff0171032e1fa84d50c26515431b821d099a1a3203ac0151cb6018c6f78075019638f413780db87d23a12065c2a91a6a07ec05cc3e11d4501d612a80870106018c6f7845f002a396c00585fd0bf6473c0a781551942371c01580ff022235ac03a803b1d0a0dbc4f98ebb1c7a115402780cb16fe34d404c87ba80c7117c00a8e5b001601742fe85fb02e228b403080fb04aa371c03193932666328401580ff022235ac01d80751d0a0dbc4f98ebb1c7a115402780cb1a6a036c04c915a80eb00ac12a80751d76027c71e82a9019634d203acd6b005614dc6e3845f19ae17ec2fc8455021e2334467886f0fe620642148fd5029a3aac75b8e190abe12a430d4063802a396c0f281e31d460aac69a4015801617f42fc801508be03f408e8e8500c637bc0b88a2d02563e1c12a82731d7638f470c85ef1d66043c46688cf10462064122814d065235ac75181e51941018e00a811d1d0a002c0318f8b1ad602e475983fb1f4609541398dc700ea386205cc015023a3a1400580631f1635ac2168eb70a5602e470c8ebf0e02048c45a810f280a3aea091c00b1f1635ac02e88130ff25a547ea8d351b8e07bc91040b984c205349ee8f1a80c7005408e8e8500c602e4759406382ea0fec095825504e63aec0318e18823b09e415f40b9802a117c05c8d6b0a6e002c08e816508aa3aec09581450245059602e896d02c9048e1ab8d6b002a017466b806d088e3aac1fa84d50c26048c70c814d10322034b4a873d1a69048e30c85e6823b005445188b5021e46ec75d40b98a6e03f402e816f077e04ac02c8e851d7609541398e1900c63acc035c4550a4a043a00ac0151d0a01ac08e80b90a6e37bc7578eb308a2039c0058e171d66002c02e8d6b02ca002601d852b12da4ffc44e88a10012) (ReplayFast.packedGroup 6 0xe40478d730196356406f81351af60fdc6b3812d026613dc165412d82d21f8476c812c826b33746ac80df091205ac27a87df02670b540f48d55115e3462096d1bb1b01023e244812d07ee359c04785ef1ab1023e06f81690fbe023a096cd7b025a359c0b691bb1b0201ac29b84f52625023e0f480b51a32023ca08412d8912117c039811d1ab228a46a880df12ba14dc56441239aba5c046b0411581f6016413a80b782163572021c27d016e010c0c08d511af6111c030410b8bfa17dc085411180721f0407091bb1ac5042e149822d10361f845a340f781e2332c68c40eb87d2359a065c5f31b0902f61498b611ab901a62fd85f9088e109a02ec00b00ba01a2051c3e91ab1027634880a080f317b46c24069814607246b7405d801601a4051805c80eb0fa4745405d80f23b4c295805c80d3002c0518069036e372c03a8d3b013a03dc52f4075820600ec2fe85fb00e902e6027804d0096347469885ff1a51028e256845f2afe1f6a03ac04b00e901e62f68ede80eb0264147406982c6070c6fa405d839e3b5a018c25f0459002e0348eb30172002c6ce80311ad6040402287ff00ba01a4759800b1b3a00c46b587f3042a255475b405d80d23acc0058d9d017200c46b58101008a1ff4405880500ba082c23e8def1d6e081c0338078806301a401840658c321282018c06500623a9c0058d9d1d6602e405e8cfd01463adc95c8eab088e01840e088791bde20144f08074817b02e403280311d4e002c6ce80bd037a06c47558def1b8e111c09980608147162c03280311d4e02c40658e19014609d407540a38b1602c40658e19022200c4753800b1b3a335c2fe85f91d0a028c08a8ebb27e2186401a83f907ea0c1c11c89931d561a1c085844700c218d443b8e3d104e32b208ac0b900ba01aa051c0a300623a9c0058d9d009a17f42fd803301fe04249f88dc71d76024cb68810e822301940188ea704aa03ac742826904b6051c75d40eb82f250f408495d903ad032e0188ea700ca117c065825f04c2396c74280db81fa0efa065c0b900ca002c6ce805d01963aec22a806b1d0a036c4088ebf0be626e46f740db814600c4753806508be002c6ce804d00ba481c67380d5077e396a065c0a300ca00c4753800b1b3a01342fe85fb0bf2036c74280cb1bde03ec0bb81a91e7e371c71e8105012613ac55040cb8172028c03280311d4e002c6ce804d00ba335c06f80d102723aac192832d019638f206dc0b9014600c4753806508be002c6ce804d00ba05e41f882bb025637bc06a8e5b01a2081c75581dd101902e629b806500623a9c0058d9d0a72257475540a380623a9c032803b1ad600e467e80a31d6612b42fc8a530016367405e8f5f1d56394c29c8a2a814703dc22f817b137e0162042d4dd292501960328eb300d3175c75f406580ca37bc75780851ad6002c6ce8069020a0ad2034ceaf00ca37bc0428d6b014634d403480b903520e7c6e340b98016367402685fd0bf601143ff80db0f7d028e75780651bde02146b580b90146036e01c8300814703740188ea700163674026805d0bfa17ec3df80a30ffe130426281351d5614dc98940b9810a0b646b5408580623a9c0058d9d009a00ec08080850a6e14e40348eab1a6a4c4c06e84c10146024404c8cfd0356371a051c5fd0bf648ba042c00b1b3a11444748805114a01744b6811080cb3abc22880e700ca35ac0188ea7001636740428cfd014614e475580b90a56570c2588eb68173002cad18d9c8147002c6ce953d11d23adc03c8804810b002c6ce81010076013402e85fd0bf6081c40587fd0f7623a404880691a6901e60188ea70016367443c80611d56169cae1406980623a9c0058d9d0a6e14e4aa08eaa80cb3abc073845100623a9c0058d9d00ba081c405886f00c23aacae1848928a213049898537292630fc03c8dc680c317ec2fc8539085100c60308eb30bee17ec018844d081e14a475b81a71ad6002c6ce81b51b8e07046f7842d064a072c09d955a80c752f4a1880a280c3018c757808500c63abc0058d9d00c235ac08080310bf617dc2f08eb70a621534033840e80c700c42fd85f71eca112c20680611ad614c475b849719fa018c0dc8dc680c700c42fd85f71eca112c20680611ad614c475b849719fa07146f780e700c63a140058d9d291a556c1ad812480c717ec2fb80310896103424b8cfd00c235ac7b285311d6e018c0e28dee80c717ec2fb80310896103424b8cfd00c235ac7b285311d6e00fc073818100163674026805d0372371c03187f317920bc4103880b101e1ff43ea812104aa0c941b84063809a1ffc3e8812104aa4eda030c0310bf617dc0318ebb089e1034030806880c705ec0328eaf0256396c0318e8507d202162f78dee80eb06d46e3406380ca3abc2fd85f70062018c206817b016e178407b8eb7093633f2032c5f70bf600c40318065081901a67578065892e124c67e81cb1d6d018e0bd85fd0bee01b422584431d5e3aac0958e5b00c637bc03480fb104a493c40c8e19045a0a4c180406382f604ac72d80631a6a378406d406382f604ac72d846900c63664032406380c601961548e3c80c718dc04284ff08dd00c6435886310b2209c3f487fb00621104036844d0896113c2218eb31d5e3aec75580631cb601946b5807501e203dc69a8cfd2b560aa42608e3d010b))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc03a8df480af06fc6fa4043a372368a003c00b00ba007c008800719ea010c02b8cf9011f06fc1f48ce880af33d40df81b319ca0c2c67480e500ae46e46704057a92614dc29c895d1a09010e02e80431a15001e005805d003e004402b8095000e01cc74a85ed1d3d001e0038073861646e2003c56308be06fc0b78e571d3637ac22a826700e6001c02c80f11a62093c408808e800f37ac07082670ac601cc22a803908be17e42fb80830146194436f808f101a203c92d80972846001c05c8e8f016a12241bc40a390e6512a04ac095037e00e405181b3022203840858db31b1a362422a826702d653948cd8293009e36440c38d948217038401c804d02c2042c6db82e91bad042e0b0804d01c200e42fe85fb01260054082880b0f7e1b940858e048223379c6e08d9701be1b94087c0151015042e22a82670fa1028e01c8e571d36366c76a8deb01c2099c22a93a6812b06fc04a81b30146395c6cd8deb1b86057400a880b01c2081a051c5ed02f60c2caed80332c1e12240dd825504ea00040858e30812b39c46d68dff01c205740d98dd100c300542a440578016017400f801100ae02540308563037e00e46f380e11b1a013408840958016018406f816d00720254051804d00d70fa46cb406180d601bc0d980df0bda03dc6ed880b00c200546d940f782d2081a030c16901be00e4405880f002a3b64030406b86ae00e40d981bf1b6e40f47028de71b1a024c00a80e1009a057c3ee87c1016a112424495c31bf1015e03580f7037e015c6ff40f781ee05bc01c845f02da06cc0df8db71c0a379c08780e1119e028c92d804b2a16348c14980f11bbe09ac02c406b8baa0fa410283571ce239e4134806a81ef03dc71a81bf07d2378a07bc0f7062a46e207bc04f02de0d5c01c845f04fe016451680d50baa03dc088ce051bfe05b405140f7809e00e40b4806f014602561f48e7880df0fa473840698126013c2fe85fb0bf22a8408284ea80c301846d3401f8022175400f40578bda3822021c5ed1a29007e021801f00d2015c67c8d0b1a0234140b6810f08aa22dc450856d0a6e257202bc05703ea01ba035c4550bf217dc329887311aa203c425808f02da01ac29b8f8b23720c94158408f9bd6037c372406f9dbe26147784057837e00e402b8ee51d1e369c6fc84551daa013406f808e80af00e40378d8d1bfe37ac02b804d021e028c46680d7002a348c04a8db681d7037c0488207101620343f4925b2b5602d42608489273d02f61fa84d70c5e14dca4988af1b8501be06f8073040e01bc405880f002a21cc6d6810f1b35028e22a808e80df01cc103880f10e606cc6e1810f1ba101a600f80431a223b6c74d8eed037e01a200ac04d007217f42fd801480d33c04702816d0366375c030d21127c5007e02180fd00c2344476d8f011d3600e422f816d003e01a406f81bf1c09007e130825b1c5a007c7284069888e01442fe85f90fa6034409688270a6e36cc0b78f8b1f0e0c941228e5080c3010c07e85fd0bf617e4224806908be01bc0518cf91a1609a408788cd10de208c21480610a6e33840b78f8b1f0e0c941228cf0814701cc224805101fa00e406f80a3011e02f412e82631c72007c70a40bd80a2112404785fd01a204b429b8d9b02de3e2c7c383252a4238e2051c0df007201cc22480510bf217dc74a82691c5e1f4a039c16902d63a52037c06f00f200e4051807302da02de0df8dea814701cc2248051037e37ac047c2692996043a037c06f00f306fc674406f81ae01bc039c1bf1bfd01be22485fb0bf206fc6f58d23021e2334437842900c214dc6c681fd260901a622480510bf617e46808e8b1da600e4134816d021e233446a886f00de10a403080df0a6e368c5548df4808703f42fe81b306160efc1fb82792606117c22c8ed3064a340476d8dcb1d9a00e40df8df501be05acaad95211b460cf472140119ade337422f80390022570c20b8d73006601a46b380431b0201e46b183f700e604746bd8d591aa228a406f812d04ba098c0914079889200e42fe85f90bee038413380791ab203ec0be805904ea3574149822d10422354329407984ce01442fe80791af605ac09680d11aa214dc0b98ee102a635841929520808735bc0348d672b8635cc22f85fd0bee2d841f88d5d1ab2037c8dd8d63017a097c116881f10ee1f9407b804280d3570c6b98051011e358c03c8d7b088e05b40518d8116c2143c6ae84c104c201a44378110814705b42238051007209a408788d500de037c2ee8d58811f023c6bd85ef0145023e13280e12b8635cc02880390bfa17dc223816d0fa201bc40c88d5021e36045b080bd045a3572008c45f19ba12240478d6301d6356407d85ef1af604546b38265002236040998d51145a09dc05b413382da0994070803919aa17f42fc85f7025a35cc1fa84d527e2128c6ae8293045a205c4118aa11ac2087443d412d809a14e4068401182da099407080390bee115408788cf11aa496c40c806f0022013c0268d5d1ac2354413581711ea5045607d848919ba05f402c8255022903ae2558489025a496c40680eb1b020fa46b3827d026503ae24484ab025a496c40680eb0912099c0858d5d04ea04ce4dc8d5102e606ea096ccd505aa2d1c0f48d551aba34641f48d67061209d410c84db115d032e13b861925824fc2047c48919ba) (ReplayFast.packedGroup 6 0x4a74405880f0fd238742ea910f221211a413b942f00b20fa47b980ef217d019600d9577205201747de905102c600ec0ba800900c2081c40588110fd21754ae99109221e50bc4a1818d04ce3dcc12a909f217e36e419e92c280bb00240839059087644047b989351dc201a200dc00900364c1482c8f8b03fa44047b982af213e0cf449a401ba216111c828816b00a200240308fbd00962f348148103040e20343f98cff2a263f54b3a910d20a20184885816b00122f34814820710161fa42239101003607f47b9942f0556442408e90be80374144030910b02d6002410388111116525c1a085cf0036167488486df18b24b242e5404b9f7a442c025967500ba00f686e8261007901768858fbd007641440b5919a8097414401d90dd07d242fc0b5924d21ba096c130909f20f6085cac18a648013414403085370a96156c885910502d60144223805d1f7a00ec03290dd009601ac1f48009217e443403989870ad222741b094fc80e743747de803b00a2442c82896750036173c2da86df03a244247eb8f73098a49dcac5803d807a41ea035c04b00ca01742a5855b220a414403090dd1f7a442c223905102d614dc1f48009217e44340359675096201ca025c065009501ce86e90510036173c21685b50dbe442479d93d31e323dcc7e6907a80d74ffc08181b92051019602e8fbd0a96442c2ad9105088e414429b806100ca01ac81481b92a7a4432035cec50b721894007806500ba3ef42a5910b0ab6441422385372ab2443419985b506720cf49e9806b220101be1578f7280cb16e402e81d100f64bdc0329101067a01ae7b98069855e427a032c0a501a501762ae85551d8a041c39b805c80c3039c06f80d922123cdc72f8f7280bb05bc08385551d8a012c0a78057883646e2027c16f020e3b1412d826904c2427c887907b129a1d02025c1ff14c90056228801500874fac884403da1ba096c134909f1bb2443a018c051043e5504882401f81c6035c8848f73003307ac82a4015888e113488283f52205004636d93ec800f01740058011000e007c021801502de04ac00c80731cad006600a807319f202dc0b780191a6203c405682771c2a012c03540198032038404880b30fc2206c0188e1500ae0aa471c40318bfa17dc0184019852601a200ac4670bfa17dc0278019007a01840d982bb07e236dc0788ce9002a348c40b82a91bc6015c6ef825f2075018601e85fd0bee33e46f580fb02ee027c0568e3904aa09dc70a8293045a205c00a8dc30552077c698403d807a395c6f58177025500f60bc83f10256379a00cc04f08ce018401e801900ca01a60858e1480cb0c2c0bc812b1b3e384201eccf501b633e200cc03d009a119c2fe85fb00ca06cc1858179057604ac6e08093020a00644018121064a0daa032c0df007a05742338e570dfe04ac0bd8e9501d634c405e8e8f025a095c27c8e3880c317f42fb80e500c200f412f80650526012c116881b0fc201a4035c1b31b8501a623381b3057603c40514065809a119c2fe85fb19f206cc185817905763394078810519b202643df87ff0552048467883252b6101860308cf900ca33b2030c0e502ba06cc0308dc31b760c2c6cf404f88ce366c67081b302f20aec1f88d89025603c46c68d971a3a012c6c8805705523652025c5fd0bee097c14993f91a65010e00f80430096013c0df8d8c809f05bc095804f037e379a027c16f0bfa17dc1328079037e01d4034804f052608b49fb8e3a80d3119c13b805700b2378c07882a91a45013e0df8dde8097012c670816f02560fa467a404b82d2119c01c80df00d2012c035816f02560fa471a825b009e39ac1fa81b31b820d749f1404f809e17f42fc844701a21f4c29b882728023e2a035d1bb00d5012e034805700de012c04a808f1b2d025602b8d9100de17f42fb8293045a206c3f0950d03663622025c0df007205a42fe85f702de04ac79f80f1012a06cc0258293045a206c3f0950d0147332c690404b9a5a012c372919b1016111c3f48e6b1e3a0fd42609000812b05bc0958057016901be13080a31b2205bc095406980d20954130825b0222015c0518d9107f6389a034c1b300d236240b7812b017101a60348dad02de04ac037406982d205ec09580691b2e4f8ca72848905262d846c84069a3720bc418a80b501be05a42fe85f70cb5010e00f8043012a01a406f80d5036636fc08780f682230984706810b862a367a06ac01f012a01a404780df02be01840d980b987d2370205ac3e91c21028e13082651c2101a60218095037e378c02b8ddf04c202d404080a300d2379a051c0571bbe17f42fb80a2816b015c6ef85fd0bee04ac6f380a3852608b440b801500e90256021846719e209c404a8ce901f6025e0bb8058812b010c67883e919ea023e07e80698dfe5a5a02bc3152d7d010e02b808f0086209c1f4806900eb06cc0df8db680d300e402685fd0bf6024c08287c280af46ec021882310160cb467a805700d2379c06f80f680d300e423380fb00b209dc70881a900d2370202bc1771bce037caad81b31b81007e680801f2376399a021c25b0085007e00f8056808717f42fc8cac803f01d423381b3061605e415d8dcb025603547338043002a1f7415c950a800f002c02e8011003e001c6808e6701c206fc6fa809503660c2c6e591b91b46057403040959cce)) (q (ReplayFast.packedGroup 6 0x1d7c478403f85822cd200fc383003d00f6345809c80671a5c208403180760322015c035065d007e1c4838680371adc25a401983162b9a00ac727120500465d38cd28013006c004801520a1002600c910b0012400c0088539220a00ac7b981eb064e007a015c05d0035007e00d8f3701c641548844011803600648858009200600447de847d221a071479b80e30061006e00c910b0012400c0088fbd02b6007c00d9105088e00ac44f856c805700447de80092006056c407802b040e4142018c5e9221100ae00c910b00223ef400f802b0a56015a00dc01f0022006401596752216006c7de402b8012400c00893e51f79007e00c910b0012400c0088fbd0202056c02685370a72441400f811f0fee00acabe953f00624422015c009200600447de810102b6007c08f87fb114a0064885806d0add007e00c910b0012400c29c910500223ef4b3a801b8a5629ccae140198012400c0088fbd0202056c761800b0bb2414400a80192a26081c405880d0ffa1fcc4749523002614dc289874f05ae0d6c3ec90dd1072574c17f8263221d00662ec9051002a002480180111f7a056c01d804d233600642ea91088033176482880150012400c0088fbd02b611142299105221e081c40587fd11d2548c29b802a8023006c021800920060414008801f0032440a00fc033221200f400d8009200617bc88594bd12ba441200cc01b0022002480181050066442400c80332212006c0de8f370382443424d80fb007a05dc0049003009a0584a5e844d0a52441422c84d300b2007c0fb40118066442400d8011003317bc885401180223dcc01991090032006a008c01b007e035c008403f81320024801816110061ffc082801b0066442407d8177009a011485f812b221e4e1c83d827300b2117c22c9103220a00fc1f98063031a1efc313810d213d0116004900302c2006c019910901f605dc154909f013e443c22a8267049e0042019c04700360704019910b08a23cdc071910d0932139c02290292b6e1f9c44684ed0982002480187e11002041401e94bd220a4c4c88184bf0a52307a023c5d9003500f600d85d9007901160d4801a808706a4814403d8012400c00d81a9205204140198f37221614dc02287ff24b6024c2ee85d3221256f48864033837a006a018c95d2205006e004900320a2057400d910b006240a400a94932ab6081c29b8539064a203c882842d113e44342fa895d20d2440a018c1b520a2005400d910b0012400c0ae910d0bea3ffc7b98207101a203c92d889f03623cdc0f484890936440cae18ac52209006e00d910308c2414400a817b0012400c0188085205100c600d910308c205ec2b985d52212173488681b11e6e126482880150a6e00c200dd051002a0024801801b0a6e524c81481b10065006e2ea91090b9a4434249844b20a200540bd800920060574019820728a20494406881104aa2194445963503c244141f984c5081a3dcc327801a8067175488485cd221a414400a8f3703ae124c2258009200605741039451024a203440884c124b6222ca9386c103c23dcc1618d03217d00c6004900302ba081ca498c3f205206c479b402b864a002480195d3233e026a00dcf5b08d2443a00ac0e72212037c06c80151e6e3dcc27a939a802b037c06c8f3728323dca008c1bd1e6d002600485d90012004400a801f1e6d0056008801b002a441200dc00902e2079c19381131ee600cc06e8042802b005488180090036437402381c5037a40a47de910b221a05b474e804a802b00240f3801b21ba011c00881c5037a40a47de8103221644342958015217e3f543fd88a502e2177488480dd04363dcc88784631e4100567de805b00ce392c0748f73221220dc26c96988023442c00480111e6e06f400481c5221a3ef4295804720523ef4081801b21ba05b400a910500a2111c3eb826504c200f485f907b2206179c30380ba802b011c8148103001203cc00d90dd02da05c41938015043e1f5c12a826913d6443a008c01b21ba442c0b68047205200240b881e7005644142ad801502262aa401980ff1f7a4fac884804f0022125c8818031007a1f5a027c03921ba442c0b696750062550401e95c31ee61f4424486308057011c814803900364374885816d001205c40f395531d8a0144223802b240e1fdc0278fbd1faa015e2e9910c809f4c1402b8ca08057011c814809300364374004817103ce0994134804f007a42fc887802b02564422023c01b001229acabb81a90a6e156c8858fbd220a06ac79b8047035e3dcc886809101ae14ac885844700a23ef401d90dd1f7617744c39109007a00aa00dc00903ce3b14312872f00be427c030801b220101860f393ad067201ec2db81cc80bf0cf413794991291006e00d806e80bb0374025c5dd2211006e00481e701da006ca4e8c65272500ae88196751d25006e004804703ce3b14312872702e2554c2e985b527a65a640ec802b0e6d0026004804b179a33fc880801b220a01747b982ab055e42fc84f8279067a5264770405d89c607f49e989208097006c882800920a2018486e816900ba442c00a806509c607f4aa080cd27a64c14881967522123cdc025805f017d019600d910500ba442c00a90510012018410f804b20b2299202ec01b220a00247bb401b80ca437400d9577205201747de905102c605d4030948d040e) (q (ReplayFast.packedGroup 6 0x143ba8d2f0b662cec28a8b2e812b1edc2e8819916821a0c0028775215216cc0638b3b165e145404a8b0913ae529a04acb2f0f6e1a0c00290a9018e57e458883bb072e19fc2dc8b36812308a48a9961f0535023e3b7863f1e8e1092046d429087a142c38540499b9a414c35a8048808302043dc400585f2023c57685d1011a2bbc5458005155e12340c88abe800b023c576809104422b7c0028abf0b1a11da002c08f15da088456f86df05f2174445e8ae5075e2a2c162808d15de1b0c3ba86bd2152031c02095670746573c5538ae905960a0c30780050786191c1248473158d024617c808f15da1b7c2e8808d15de024455f86bd21522a2c06382c5052e0e8c55783af2b89024617c808f15da17440468aef0d862a2c2468aaf117a088456f847126022b6c0488915111e47e4b84864712a22372048c08d11b62bba047c6df05f248a4046c08105f1022614284730eea51bcb2d924312221c5a01fc03f00010216367837c81072ac41cd83a7161d02062df879d087d01feb0695c280f751ec937870480f32d040c58b3e80b30a0c1438b1080ab01fc661401f803e015452282e100061c2c007878100b20c742a095d280b305ec2a0857280ab007c170809105c21e0400785410067551c164401f80b6000e03d807900aa176c001801f25c64694789850d0a1601641ec401f8bb601e478980550006007c233850d00b210b401981270ea501e62ed82e10a160dd4048808107224b8c20a906480ab176c17088491f1e01ec971846700f203ec20a8fe500aa0c6a03ccf8f00f6176c97184670d221a2c4248f132bea0aec03c8505140901e62338781031e023cafa82bb03a212bc050405584ee025a019c4fb0b95000e3da80030ed61d9c39982e100aa007c019808302121eac99291a529661a64145807b25c600dc200959f16c201e2041c0030ed60b8418e95f5064200cc3b38733003e48d43d59325234a52cc34c828b25c60cfc2008193006d00ce001876b00660b8436b80550f020e44345807b25c61fac2338f132bea0aec0e8403380061dac1708fe5035204a41c8944f00f60e34345841525c60214832837480071e0400782e10d0e049c37b80550f02003c17086871ebe007c02580030d161acc37a86f90de60e44a0681170a4600d41fe8077010200cc7894077846e2382019c01f02ae015471082e1010609d40408033001200041f3905b0b0e30aa019c4dd0709000e007805500961e041708687003e13ec62c92b50bba000c024828b0129007e2db807701120b840198391003e1e0420d809b027a08c4046409b8f02106c1708391234a1094111808d832e02aa044c033014901de7c7803380f601dc00781f107b200ca042c08b08ce117c95891ad063500ce1449347033601dc00781f100660b848028d45085a141455c82a2810306a44d58275063901de03b966a80f70b8438d407783da0e2400781f1051610b404d401f85c2003c04380810bb601dc34c828b051207c404680ab0eda01ec0a2808511c20b24971833f013a05e4044801e810b0b84007808d0eda0a2c14480ab03e21a640ce80ad0636021404f40ad8eda1a640408087001e4ee491a809fa5c60cfc044407b85c2003c03b808d0eda0a2c14480ab03e21a642ed8081010e01ec9a3809d277248d4971833f032600dc044c559080101ee03b800f03e20f6203bc5db01020224170800f0f0246941c8807b013e16e41ec80590ee2109403b883d0e625a7c8cc409f9f1e0b84044808100f6027c052407b85c20e448d2807b02de2672052c3d92349028e1458036813b04a44ce408385c2020c18e8181064209d409e408382f604f4170817b013a020c2f692e3012709f4832408382f6119404185b70ae5020e04982e1072246940d4808302f6027423283d900b217b4789409f80b2398204ec09106a9026e282809585fa075a049c7810bde17842828f8f031e075c34586910fd5024613c89b2811f063c170831b011e25cc351804b03ad023e1058f12810b03f4a47405986ce0da402c405f897e017a03cc66311c101d61b690fa80e706b41c9406f8d7a166423c96c5209e1edc0db879280db32c40c58cbe80d7063c0eb40698b26164463d406787c60002032c31906420b7cad340498efa012202ec05d2cf1018635a96cb052a2d642d492fd00c22daa031cb6d049a2bda030c3950f6e475c1dd806116d216cc54940618f6e475c2888af70b6a1aac1428b6508e6521202fce49183d01762958fc680b7012c2fa40578b2631ea028c75d0a2e1ea447f878b0ce219d4980404f8f6a5ba2026c27b14e20b22025c5a9009a5754026804b0b52334a026c051009617440268603009e16742d3867b183e4b4c9118c7711fe16e4453890e80a317442da85bd0559013e2e8804d00961a02026c5bf0b6e0ab2025c59d0b4e17440258c7b009a013c2dc8ade809f0ab42de8c9518660bac47f9141259e316a026c59d0afa012e2d485d1009616d42de82ad009a1d74652404d809616d42e885bd055a16a456e804d0b16145c94487cb122e5a0a026c04b0b6a17442de82ad0b52169c560404b8b52012c576804b0b52169c2dc858b0862013463a88d10f96245c46d404d88e2162c36893008097169c02585b9009a30acb5c8c1e809b12cc9048c5080972afc2598850808f0ecc57a8008808b51e4acf870a8087) (ReplayFast.packedGroup 6 0x556c8124031ab1e417c3354025804200642d4802b2dba16c43bd80fd05961ad4b6586d71fc6234c28282950e4e1cbcb1c80a10b7e177400b92dd246a0d42010c0450062009400c96e10b521e7401586b52d9616dc36b822b04f6012401083750066016a024c66b29aa118c2fa81bf0386017402f4045859600c6012801900560124341402fa1f643c424c8f34805343dc87d852b1f69009e1658a890001009601582f8803300ac01291f10032009c55f4019804a00ac02c808f2d9600242d487970e4e1e64344868523e2015400c8e4900fe3ba420f94791e1e18f42fa808b29de5c343a1800100ce2d0437d83ff16890066012802700560164b6585a923e2006401481bd041e06ac0618d43005e10742ec805d012900a601285a900aa023c01585f5005253c407a8f12805300ac8f885a900c62812013d6cb005647c42d48055011e082c2fa83310b7216f4aa38a0500c218ca012c5a900320154047805900560e5401285f5004e3ba401485b90b7a551c7df8511047a471472481c9273601140618f9b26de5bdc017821f06463c5c000807d2b4a0a940ff8f1f1ece00c48cd875d20590116aff80968053023c0638027075e0e5402c8aaf15a62a2c5728487157d009e01580550b5200942fa83af0032023c02c92c70cda072401380c100523efc2a585f51f7e021c21b872f0e4e01141eb807d069e0db2022c0c724de36f41368e6107aa195c5578a8b0ce62b92014c02b00aa16a401285f50cda03041648025005601542d485f500b200a2013c02b00aa16a42fa80590b723efc0138029812e00a434140279f7e00ca012c5a900b200ac0e18025131e0b42012c20b157e070c2d4805500b200ac16880451c910066012808f00b215d403c85a900aa00ac00c820b0bea16e4aa38fbf011201b41698026811316a402a802b041617d42dc8fbf2a8e0164164809680ab00ac02a83af2d960b4202ac08f01361414012805900aa026c27d850509ce009402c808917b62ffc5f2829117d502262d4809b2d8a0e5427d850509ce023c01280590776031c04f80a5163a303c35586cf011102960528b2f05222ca2052c487033e314204fcc3b1682067c630409b80560b4202ec05d2cf23b74893409595a22aac2468a80804b009404a8ade812f1ad415e406382f618ca012c5ad012a16bc04b80250442018a037cf3521f6126c8754063955e2b1c56d8b3115a501860bd8418804b00ac2cd91d714f2166c01591d704422a44015859b23ae009403085af033e2a52030c02b00c2018a012c5ad0056166c04d95910d7a11e43c981850b3e475c02c806f036e211427382210d06031c3618615004a34dc1628b0e813701bc110859b0056167c1ca85ad23ae084404d82c51515026e1e28aad15b219fc54c409795de025604a802b0b520ebc0c78d42812b00acb6e809d00b216cc59d80c7109a32a2047c02b2db9011620f917900890166b6f802b805600e60538081191d00ae04a808f0f6e1a0c02c803900560e541e089c1137a489416286c3122a246444787cd23ba59146894005800a1a0a04ac3af0055023e3db8683007200ac00283af0b7a2f9202cc03900560ebc58840398f6e1744341802b007201641dd8395050e023c38e875d06f62cdc92185b512324894594408f8776478c488884f0fde354c063405987761e3c1ca86c3050a53d42468297034a217441588e513ba214c0c44039877600ac3c783950f6e1a0c36185d1011e01641428195073a53d42468857052e217401c882b13ba30ec1f683eb255e1934327816901be46da02cc0591676259c4b1808f0f6e1a0c30a83bb00560e5433c86c3012a478c3348915122224648df888f109e1f3437483ed07d6039c0b48e6906fe130c17a8c08812b1d742d68b3680b30164047c7b71fe101663db868300560e5430a83bb0f1e1b0c2e8808f012e2d044b389630c2a0ddc1ca805907761b0c42e87a128ee0fb41f588e508e6071c0b486e70dd21934308408f87761b0c1428195073a53d4246829710ba51dc01c88e513ba30ec1f683eb08e64774326864f01be3fb2015c7b70d061b0c2e881990c2a0254162809b00560eec142839d29ea12341cc885d28ee23941f683eb08e6216c8ee402b814a1edc2e88683000a025404f82c503321dec5ff808f018e573c600876f01562f6c35e93530e5e0b2c14c94a528f6466411d823d0c8643fc045802a81571edc2e88683000a025404f819917fe023c063809b041602bc5f5408f8f6e17443418005012a027c0cc8bff014a026c16286c306a642a43428beb17b622ec2c686470c923004165808f07824302052c7b70ba21a0c0028095013e066436180a5018e42a405594a7122a2444447884f23ba4a442de843881572e942468bac814b559c5e38c851749027e34182c50332489c0c782cb075a513c063823b2ace0a645e3409b812a1edc34180050ba2026c0989227031e2f041d683c6813702543db8683000a17440cc809b0b822fe465483bb091a557c17b8c3281371edc3418095000a174404d809d8b662fe204dc48d0322144204bc471050e4f3a04ac7b70d06001404b8b092bf22c441dd8095163a2cbc2d9891b1675025e3db85d103322d042fb8683000a529c3af8911012e031c59783530e961a2c7c78b1105b656a42d98b3a812f1edc34194a712261d7c2e881991682)))) (q (q (ReplayFast.packedGroup 6 0x2a605484d11b41015e02b808b012b026c2c680608103565400240038756000a026c18f0009011e0ea8e171abd010e05b863b042500160218005155d010e54580950102011c3578043009a16ec2a18ac680870254040824c800b025400280428273543c41940db871e52cc06d82ef0425036e35d96af29660e340c98212819b1ab489e40ad9f2e16fc06d80ad1f0a57747f48f97008a349427285c50199036606c8682811b0234341403380661a0a026c04d0d05008e01186828037006c341401f803e1a0a001c0030d0504d630086828267402c3414131857a1a0a096d0530d0504ae1288682824f092c341412587b61a0a091cf270d0504866e68682823f1bb434140d781ae1a0a08ecceb0d05045e1238682822b4b8c341411388561a0a088c30d0d05043eb758682821b57a4341410babd61a0a084d49f0d05041e39d868282031cc434140fd86761a0a07dc6590d0503de37c868281eb1bcc34140f38de21a0a078c6eb0d0503be36c868281db1b5434140eb8d6e1a0a072c5050d05038e27d868281c3143434140df8a161a0a06ec7090d05036e2d98f9681b313dc675915f2c0d02367c7801f0412023205dc3ab017500f634b803c81af1ce414640b78d7608cc05b40d588e211cc60940d38eba009a04ac095008d03468d58012819b57740568fe91f0a5ae4205407987720f0403c40c982d6081c58a8810817f0324aee80be819301ec9d0804515de565414080492cd2010414e892f0d06241405f80c700f601241148cc3044a4e841ab82f30d660b9c03d8773031e0f242dc85b3004e32d428b861f199219643b794b5062e18840a483f5003902fe03d8049274202fc17380b9076a0dcc65a95d700f601249d08aef008a59a44978283120e1abc00091e90f923a7c4ba870c817f01ec9d08bd12bba436204ac09515de011405f846b1222240456993a5151502fe01386050aa5025604a8aee809b1b7c023893712662b7c05f8abf0d6e16c428285ad16862f842d78aef009a009c9e99313158e11ac48a8913122223242638901253e2b94a0e8ae915a618ac36587610846097422a85671ef64eac89640bf95be16c4026800915de011c35685af158e02fc4868aae817f1b3c02383ab0b5a031c21784e0809b01140234037833600da019c5a700660132002c3cb000902562da8095008a2b1c389858f15a502562d68ade80932a2c2d98b3b151616e459b8a8b00e616f402296b916421d74024879e80e701cc5a94049922224040248b2e80e716fc5454045874e025459d804500e60e941d380bf160600141e68a78817f011403983a706261bdc1058b33014e007c1954045817e0e9c022875f229e2cba05fc3a700e60e5491383c105ca2a0205ec3bd008902ee0c99574812b01cc1ca81a280e70e6c1d38b1080a70fbc46d40498b1e4da2020c6df0081009e04a8b370092329c0138b9717e901262df8ada804f012465386d115b602541e0802710922cdc64c8c730e8e59ca013c049194e025456d80c71776014caca85b3166e009c34c8c950e321bbc61580b10b4e402a029c049194e2ef423f8b36809300141e68ada8047141401140058b7e02043e380490dae586402585b118b201cc56f8005008e2ba48b987af214644641218052809316fc024408da0a60b3c300404380862a9a039c76b011a57843b58767011a45cc39a85bb0b7e02f404080730596007c7cb90e71ede0abc84d4073811a020439a85dd01f20b2c164827b0c0201cc1c5408d8b7e1dac3b48081017e01f439a85bb017a02ec3b385d9222e032403e93930002023418282b9008902360009317011a2a22064c2a72dca4d7205fc0810e6a16ec2df80bd0ed61d9c90082a68087010c545404180820b4200fc3ab003d02f698f92ed072502ee2df876915b5009e020802681734c641d382b9252902deb57821280af15fc02b8c32802f005cb6b40b5802e2102059c01717a502be00b8af4815b005caf940ab802e31f2052c0172559010600b80408147005c660409f802e2d4204dc017188d025e00b8c6a812b005c652408f802e301a045c0171965022600b8bfa8107005c663407f802e2f3a03dc01719a501e600b8c0a80e3005c62e406d802e0eca033c0171719018e00b8b3c80c3005c646405f802e31d202ec0171709016600b8bec80ab005c629404f802e1d5a01bc07105da0f441c98483090a0bbc01b404985960012021c01700862b7c1928aed15a61d1cb2190d9155e08d47cb4043802e2bb41d38043274a2b4a021c043158e23fc8a084810b762bba021c4730092005c1de832515da1abc577905709d2010a024c01715da1abc1d385bb158e14d45694005800a011c36b804f0b6e2b6c5698abf0e8e16c49698ade808f005c5764045808e2c341e086d114f601142d98b06808b005c0238b0d008a2c2a023c5bf14f50116b828b048023005c008403f802e020a018c017008d00ae00b8b5318da323c66983631969009e165803e804b217c3d140218d62101200ec2ed01460e4a00ccba3076d005e0158017004e16fc00c401780565b7400c85b10b523f8c39385bf0d6a1b5c010850d0ef6141405082950bba005c4698407004a16dc2ea872f2dc201ec34e850b2d964b74018804509720cdc0e9801d0c890116192834b00020d440c18a13036601141f4903320b62cda022cff5209a) (q (ReplayFast.packedGroup 6 0x49c7cf408381ce001401f95132b4616e407f81031fa6054c0ba902080ef43bc87c878d20463ec4824863908a623fc08180e728a2229c8309512807b10b4021806f006e00ec0598749017a1abc006839500520bc4056836d000216440668d2b269a43bc87c88ff08a6229c94487230a3223d49ff90f30bae43ea01dc06f008610b401482f1015a0db400090e30076122400285b9007900ee02090df21ca114c871808d01d6013406081b70392070c80e8fa9208600ec0b180e709e622243fa81511faa425487096390bae04aa026c04101d601341f2406f80860bc4056836d02e202bc03b4043876a10b401482f1015a0db4000815d02d6082c0c781ff0b720804021804109120ddc03785d700fb043c03ac10d0ae501be667806f208a407c7f78f6d1f66081c0828099247901be0208ccf2b0e40c42798885111a201c40a904b1eaa405c4a78fd8808716cc17880ad00de014c3a4804280df16e421682f1015a0db401e90fa808702e40244029885a00a417880ad06da176c002818f03f205c487340298bb6010407c802903a601f400280e5011a0bc4056836d0b723e2c2ea862300de40948268ff521ee524c4ae9316807b16cc0468069008500a6041803d01f201d403e82f1015a0db42ea800903923dbc812904d005216847da403d82ba00f2041c03d02ba01040728781023d01f60028201007b03e402080e501c20bc41b685db0106385c0e9803d027612943c0807c81070104178836d000a080c2ed80e501c64e6c0eb806d0f0202a46d0828b00fb040403e405f808214fa019c5170af500060a78027000a00cc041853702320bc400085cf0082046429b82f1010600c4019814700021e0407080f501e20284105818f03a646e4042805700bd02160c7820b07924b847d240018416016cace800104f602da000c0410416051c01880750012063c046812d00025654056842d21e243ec8269025259600bc249939b039243ac7b78fb526260ec408195130b1a316a019c041010614dc08c82f101d603940188147010a024401980dd025a03b4aca80b48067010413d8032810b01043a482f1010600c407580e50b4e5abc29b8119011e11a404280910416063c7df95470ae600cc06781750262016410180ad00be0ed405c8156812304640b3408f808202aa042c2f1010600c4024915911fe450496780be810700142d980530e9200e43ae818a80ef01b486a40038082000a03ac041003e053202fc0ad00e90156468806080a7017c046805500a601ec007808b018e027c23886b1000a56542dc83c907820a0406993f511f2504c1ab823f0296020a02fc05500a601ec00783c1018e027c02f814f01a5017e020828305720e8c07285a700f62df4b418205122a49f441891bf01220acc05180c5000a016602080eb2d5e56540c783c90512080c0a4821280ab023c00780c7086a01ea029c00f000a16e4021c07b015a053406988fb013d00fe02080e70191003e0bf808b0086003c0c3817f00f6014c03b851500aa016401f808480a7010c0bf805f030e003c04a80a50af2122403d82f10da2025c3d289151222001404788311106213c14385b9013e0e647dc965b05ba1aac029807b01a6132c47d83e902d24f8c103829b101a09847c4407780f6025c2398ff6808705fc02f809502aa01041d582e101d603942c596af000a082c7c780bb0512084c35080770126048a007c04101c603bc02f858b02fe025407596af0482042c02180d7001e49542de8138801f010406080eb00f6003c20980fd027e03ec09281290cbe0c841ab8369072a027c5e588fa81fb01044b993f11649010e02080eb01c6162cb57878107560624083864b01fa010a0c4d66b0009061e0bf8079878201ea02fc005030e05fcb35807900bd061e00283b500bf16e4002817f00f6017c06987250b7a025a085c0410b4e042a0bfc005031a05fc424818682ff0634210818902fe05e20c4c18d02f2082c0c48f8f031e513c216818b0d220a2c05d890b0866034a0c6c03905e201140c64191890219545d2418983120e541788039031b1b44024871907821abc0c68907122a1e1c3879682831b010404685a705061abc15c8831237e405414f9281248a02c40f481330fc211b440d871f2a99062e3688665009106261d58187830605e20c2c17917f22cec1af8c5a83072fe45cb8b3a82ff2fe459d9557178105f69138004821f010408740ab8222082c0b3405f8aea02ac28a805e8087265c021413d80d204f403040b3878202ca0a0c1410ccd01e60a0807881ab050406a40bf828202fa0bcc141196900ae0a0802a8023050400840198282006209bc141026d005e0a0801682ef0504301400d82820032059c141016505ce0a08ba082e305045d440a5828202920b7c14117ed05b60a08c9e82d705041ec41678282172a0b2c141191d05860a08bee82bf050463b415d82820f4a0adc2f10061055e591858f164104662de800480ff034c045811900fd026e2d9807080f7050403d408d8282312404d80048007000c046409b82ae24444808c1f01361d1c98c804882af5a0c3ae85b9185505564248004829f16e4002414d818e01141d1809e82970b9c8834051808a01420a3c5b30009051662082c882870f3c3c441418b7e001209ec0690b1a022a09dc06d140903e61058004816f0b2407c954700b5) (ReplayFast.packedGroup 5 0x265c18e80650e720b8c00481db03aa001c18840098012169c046859d008a01ec03f8060801700642d987ae80030bc40a682f1001600c40a38000800f01040174001808200340058001000e04d404040078082001c07280568017051c020800b000e014c178806d002e16440468015001a03942c5801d000a082caca8059283250fa00ec00b000e014c178806d002e16440468015001a1d2402781a11fa200a448388ff106245040408041000e164404680e50b1600340008281287e048c0f880b1056e034c14f879f02ad005602082f100da0034003858b0f020004083811d02160e0c144814527aa312c13680150226192a00bc1790092456447f914111b5002e006817d00a6005c024800700a6163c8ac88ff22d2002c0b0802d28dd002e005915911fe45a44838b4b008220c435780070b220234075858b00020a0c4ba80d917c9005e029804922b223fc8b48035006e0012003c0050b72001c00e807b002e23ac0b740178082001c178801d002e01ec3a480050b6605e401c820b0002012c9a6808d00fa044200ec041000a16cc003817900f600e400680010b7256542de80730d2204d408a934902120384164890711fe023406a81170042229c019816c800f001400385b9004d001e002800d05e2001c1ca9227015d001e003803902b5001e0208537007200142d980a50416003400082f10f020b9caca92e10792063c2de82810d221a6409a81150da2042427380e101be021417e802323d20b243e48f87011a052408b8015069a012c992801d02261ccc0e9840111b2046c201800711be2a0c62d403980760f0401c403b807200142d9805305e205340a188ff22824daa01bc5b300a60124a37809c806b0f040bc402d814e0ee40b040238082038c13993d5043200d40168022805f039407b80f30fd500a60538136801b10b4021806f001a00a400285bd031e011c0354029806e12240378043001a0e3c216802905e202b41b6820f0bbe030c0174037808201bc021800d296610b40148001011a04bc09980370416177c0d58135028100de006804305e202b41b68037029a435201bc04100de0bc4021800d296600a4216808d01b608ec01b80ad06da000405e80b30752436c83a904108a63e5411480e709e62f1c44488730ca2189c1298243212500de006804300520bc4056836d21be435c05e83a901650036020842d008601bc01b802905e202b41b68001072a00ec00680bd01661abc3a4803d011a03acb57804d018206dc0e481c305da01dc2c780050b7a033c041803f1eda3eb42d0901e81073d5415582af206e58e481a403f80820234075803f01063d0c7d782af0bae))) (q (ReplayFast.packedGroup 4 0x1c0468147001a01ec08c801300e202240cf80628027002c2b8800d000e023403d80d3002301e4b4040098002001c046800d028e002c2b8807b01a601748fe8066800f01040058181000e05ec004831f0b4e00340a38053021e0394065801b23d20482006c147001a0024024800b02f606044c18571004e060cb5c8beb02320d7c628400d8012001c02486af0016060416f865f044a01140bb817902ca163c3c6890710624052005c001018e001c106812906d258840024007828e0104005807b041a001c004800f003e016c08880110116038c0468097244a244490180548017010410680070012002c0a3800f003e016c088808d01c616440c2400b8012001c106800b028e003a005c0410016011400f8111092223fc8a091690321002e0208147001e016c071802a8013000406340078002031c2eb804b000e0e540bd8181130615c4004806102ca2cbcac881730f46244448083a1116224ba004c17b0302260c2ea8009001600340ae9114801700442c7800a801b05ec0c089830ae2001c1ca85d50012158c0ac80050b6616f409e802b001a05747e1400d8002034c3d18913098e149c013853d0a76004c3fb87f31116203402f904b01d20092004c00102f605d410681591f9e44d482e901301ce0342003c17b030215c410680871e26) (q (ReplayFast.packedGroup 2 0xc04680890b7a018c0cf809a801300240298007011a01ec069801100c20026004800b09660232005c001001500260008009001b0234005c007001e031a004c04500d20024028920902323132004c06926f623fc45384710066057a003c041000e169c08c8075011d001e0068061001605ec0c080091306) (ReplayFast.packedGroup 1 0x147029e0014000800d0012000c0bc80d30cfa31ea001c001001205e40298067000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37333 : (runProg 6 (evenMask 217) (s37333,get4 s37333 0) p37333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h60 h64 h78 h86 h87 h96 h106 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37333 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3425,Z7255,(R u1 Z4 1)⟩,⟨(R u111 Z751 111),(R Z4556 u106 106),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1706,(R (R Z5578 u60 60) u124 124),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6330,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z168 68),Z3682,Z7540,(R u68 Z168 68)⟩,⟨Z1023,(R (R (R Z4911 u15 15) u86 86) u106 106),Z1023,Z1023⟩,⟨(R u117 Z1913 117),(R (R (R Z5776 u60 60) u106 106) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2735 53),(R Z6491 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R Z7740 u64 64),(R u1 Z389 1)⟩,⟨Z1311,(R Z5086 u86 86),Z1311,Z1311⟩,⟨(R u112 Z2067 112),Z5997,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2905,Z6681,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z592 68),Z4296,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,(R Z5378 u106 106),Z1472,Z1472⟩,⟨(R Z2321 u47 47),Z6161,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7033 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3496,Z7348,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4592,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z5670 u106 106),Z1765,Z1765⟩,⟨Z2609,Z6377,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z207 65),Z3729,Z7601,(R u65 Z207 65)⟩,⟨Z1102,(R Z4952 u15 15),Z1102,Z1102⟩,⟨Z1949,(R (R Z5811 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u53 Z2755 53),(R Z6530 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z464,(R Z4058 u15 15),Z7806,Z464⟩,⟨Z1339,(R (R Z5138 u86 86) u106 106),Z1339,Z1339⟩,⟨(R u121 Z2128 121),Z6037,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z6787,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z641,Z4354,Z641,Z641⟩,⟨Z1509,(R Z5421 u106 106),Z1509,Z1509⟩,⟨(R u78 Z2383 78),Z6196,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3233 u64 64),Z7108,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3577,Z7434,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u23 Z922 23),Z4676,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z1818,(R (R Z5702 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2662,Z6414,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z269 78),Z3782,Z7656,(R u78 Z269 78)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z5000 u15 15),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z1977,(R (R Z5860 u60 60) u124 124),Z1977,Z1977⟩,⟨(R u53 Z2807 53),(R Z6566 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z523,(R Z4120 u15 15),Z523,Z523⟩,⟨Z1377,(R (R (R Z5180 u60 60) u86 86) u124 124),Z1377,Z1377⟩,⟨(R u111 Z2216 111),Z6077,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2945 121),(R Z6883 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4411 u60 60) u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R (R Z5485 u60 60) u124 124),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u111 Z2440 111),Z6245,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3323,Z7139,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3620,Z7490,(R u4 Z149 4)⟩,⟨(R u4 Z984 4),Z4714,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),(R (R Z5740 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2704,Z6456,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z346 4),Z3809,Z7700,(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R Z5034 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2020 111),Z5961,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2865,(R Z6626 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z555 4),(R Z4176 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1405 32),Z5338,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2239,Z6117,Z2239,Z2239⟩,⟨(R u57 Z3013 57),Z6967,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z734,Z4506,Z734,Z734⟩,⟨(R u32 Z1614 32),Z5534,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2491 112),Z6294,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3375,Z7204,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R Z7264 u64 64),(R u1 Z9 1)⟩,⟨(R u78 Z786 78),(R Z4560 u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1729,(R (R Z5585 u60 60) u124 124),Z1729,Z1729⟩,⟨Z2576,(R Z6345 u64 64),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z172 68),Z3691,Z7567,(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),(R (R Z4917 u15 15) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z5784 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2740 117),Z6498,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3878,(R Z7758 u64 64),(R u65 Z418 65)⟩,⟨Z1325,(R (R (R Z5099 u60 60) u86 86) u124 124),Z1325,Z1325⟩,⟨Z2072,Z6006,Z2072,Z2072⟩,⟨Z2909,(R Z6698 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4304 u60 60) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1487,(R (R Z5387 u60 60) u124 124),Z1487,Z1487⟩,⟨Z2346,Z6169,Z2346,Z2346⟩,⟨(R Z3181 u64 64),Z7043,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3506,(R Z7361 u64 64),(R u65 Z27 65)⟩,⟨Z882,Z4606,Z882,Z882⟩,⟨Z1789,Z5676,Z1789,Z1789⟩,⟨Z2623,Z6382,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3735,Z7633,(R u65 Z214 65)⟩,⟨(R u23 Z1135 23),(R Z4965 u15 15),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1961,(R (R Z5825 u60 60) u124 124),Z1961,Z1961⟩,⟨(R u53 Z2759 53),Z6538,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4084 u15 15) u106 106),(R Z7814 u64 64),(R u78 Z478 78)⟩,⟨Z1346,(R (R (R Z5145 u60 60) u86 86) u124 124),Z1346,Z1346⟩,⟨Z2147,Z6049,Z2147,Z2147⟩,⟨(R u121 Z2931 121),Z6819,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4368,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1518,Z5430,Z1518,Z1518⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6206,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨(R u111 Z3247 111),Z7119,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨Z88,Z3586,Z7440,Z88⟩,⟨Z958,(R (R Z4684 u60 60) u124 124),Z958,Z958⟩,⟨(R u4 Z1828 4),(R (R Z5706 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,Z6425,Z2667,Z2667⟩⟩,⟨⟨(R Z303 u15 15),Z3789,(R Z7672 u64 64),(R Z303 u15 15)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5010 u15 15),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2000,(R (R Z5867 u60 60) u124 124),Z2000,Z2000⟩,⟨(R u53 Z2817 53),Z6577,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z531,(R Z4134 u86 86),Z531,Z531⟩,⟨Z1387,(R Z5186 u86 86),Z1387,Z1387⟩,⟨(R u111 Z2221 111),Z6086,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2953 57),(R Z6900 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4472,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1591,Z5498,Z1591,Z1591⟩,⟨(R u111 Z2447 111),Z6254,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨Z3335,(R Z7157 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3637,Z7503,(R u4 Z155 4)⟩,⟨(R u4 Z990 4),(R (R Z4722 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),(R (R Z5747 u60 60) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2715,Z6462,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z353 4),Z3829,Z7710,(R u4 Z353 4)⟩,⟨(R u121 Z1276 121),(R (R (R Z5048 u15 15) u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2033,Z5969,Z2033,Z2033⟩,⟨(R Z2883 u64 64),Z6637,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4180 u60 60) u86 86) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1423,Z5355,Z1423,Z1423⟩,⟨(R Z2264 u48 48),Z6126,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3037 121),Z6978,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z739,Z4511,Z739,Z739⟩,⟨(R u32 Z1623 32),(R Z5547 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2495 112),Z6302,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3382,Z7228,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,(R Z7282 u64 64),(R u1 Z13 1)⟩,⟨Z811,(R (R (R Z4578 u60 60) u106 106) u124 124),Z811,Z811⟩,⟨Z1738,Z5661,Z1738,Z1738⟩,⟨Z2585,Z6353,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z176 1),Z3712,(R Z7577 u64 64),(R u1 Z176 1)⟩,⟨Z1087,(R Z4938 u15 15),Z1087,Z1087⟩,⟨Z1933,(R Z5788 u106 106),Z1933,Z1933⟩,⟨(R u117 Z2745 117),Z6509,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R Z7775 u64 64),(R u65 Z427 65)⟩,⟨Z1329,(R (R (R Z5112 u60 60) u86 86) u124 124),Z1329,Z1329⟩,⟨Z2083,Z6021,Z2083,Z2083⟩,⟨(R u57 Z2916 57),Z6719,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4311,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1498,Z5407,Z1498,Z1498⟩,⟨Z2356,Z6177,Z2356,Z2356⟩,⟨Z3200,Z7073,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7402,(R u65 Z31 65)⟩,⟨Z892,Z4626,Z892,Z892⟩,⟨Z1803,Z5683,Z1803,Z1803⟩,⟨Z2645,(R Z6397 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z228,Z3741,Z7643,Z228⟩,⟨(R u23 Z1151 23),(R Z4977 u15 15),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1968,Z5834,Z1968,Z1968⟩,⟨(R u53 Z2763 53),Z6546,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z509,(R Z4100 u15 15),(R Z7832 u64 64),Z509⟩,⟨Z1358,(R (R Z5155 u86 86) u106 106),Z1358,Z1358⟩,⟨Z2154,Z6057,Z2154,Z2154⟩,⟨(R u121 Z2936 121),Z6825,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4382 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1545 78),(R (R Z5461 u60 60) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 (R u111 Z2430 111) 112),Z6218,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3292,Z7124,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,(R Z7452 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z968 u87 87),Z4692,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1836 4),(R (R (R Z5714 u60 60) u106 106) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2689,Z6441,Z2689,Z2689⟩⟩,⟨⟨(R Z332 u87 87),Z3795,(R Z7684 u64 64),(R Z332 u87 87)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5017 u15 15) u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2007,Z5871,Z2007,Z2007⟩,⟨(R u53 (R u23 Z2821 23) 53),Z6606,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨Z541,(R Z4146 u86 86),Z541,Z541⟩,⟨Z1391,(R (R (R Z5190 u60 60) u86 86) u124 124),Z1391,Z1391⟩,⟨Z2225,Z6101,Z2225,Z2225⟩,⟨(R u121 Z2977 121),(R Z6931 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4476 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5507 u60 60) u124 124),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u112 (R u111 Z2483 111) 112),Z6273,(R u112 (R u111 Z2483 111) 112),(R u112 (R u111 Z2483 111) 112)⟩,⟨Z3351,(R Z7172 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3644,Z7510,(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R (R Z4726 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),(R Z5757 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2721 53),Z6473,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3837,(R Z7722 u64 64),(R u68 Z367 68)⟩,⟨Z1288,(R Z5056 u15 15),Z1288,Z1288⟩,⟨(R Z2055 u48 48),Z5977,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2895,(R Z6649 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z577 68),Z4258,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1444 u124 124),Z5362,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 Z2275 112),Z6138,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3041 121),Z6997,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z743,Z4536,Z743,Z743⟩,⟨Z1659,Z5551,Z1659,Z1659⟩,⟨(R u112 Z2499 112),Z6310,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3412,Z7243,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7333,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4585 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z5666 u106 106),Z1761,Z1761⟩,⟨Z2602,Z6361,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z186 1),Z3721,Z7586,(R u1 Z186 1)⟩,⟨Z1095,(R Z4948 u15 15),Z1095,Z1095⟩,⟨Z1939,Z5795,Z1939,Z1939⟩,⟨(R u117 Z2751 117),Z6518,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z436,Z3886,(R Z7793 u64 64),Z436⟩,⟨Z1335,(R Z5130 u86 86),Z1335,Z1335⟩,⟨(R u57 Z2102 57),Z6029,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2920 57),Z6742,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4334,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1502 32),Z5414,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 Z2376 112),Z6186,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3208,Z7084,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3563,Z7424,(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,(R (R Z4640 u60 60) u124 124),Z914,Z914⟩,⟨Z1814,Z5694,Z1814,Z1814⟩,⟨Z2658,Z6405,Z2658,Z2658⟩⟩,⟨⟨(R Z253 u14 14),Z3775,Z7647,(R Z253 u14 14)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z4994 u15 15),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z1973,(R (R Z5854 u60 60) u124 124),Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6554,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4112 u15 15) u60 60) u124 124),(R Z7845 u64 64),(R Z518 u15 15)⟩,⟨Z1373,(R Z5168 u86 86),Z1373,Z1373⟩,⟨Z2198,Z6066,Z2198,Z2198⟩,⟨(R u121 Z2941 121),(R Z6855 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4398,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5472 u106 106),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z6234,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7131,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,(R Z7478 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),Z4702,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R (R Z5722 u60 60) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2693,Z6450,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z339 4),Z3801,Z7693,(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),(R Z5025 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2012 111),Z5953,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2835 117),Z6614,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z546,(R Z4158 u86 86),Z546,Z546⟩,⟨(R u32 Z1395 32),Z5328,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2232 111),Z6109,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z2999,(R Z6945 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z703 78),Z4484,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1604 u87 87) u96 96),Z5524,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6286,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,⟨Z3357,Z7191,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3651,Z7520,(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R (R Z4905 u15 15) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1905 117),(R Z5764 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2726 53),Z6485,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3861,Z7728,(R u68 Z377 68)⟩,⟨Z1300,(R Z5077 u86 86),Z1300,Z1300⟩,⟨Z2062,Z5985,Z2062,Z2062⟩,⟨Z2901,Z6658,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z586 68),Z4278,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1450,Z5372,Z1450,Z1450⟩,⟨Z2304,Z6146,Z2304,Z2304⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7015 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 Z747 111),(R (R Z4544 u60 60) u124 124),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u65 Z1694 65),(R (R Z5563 u60 60) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6321,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,Z7250,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R Z7256 u64 64),(R u1 Z5 1)⟩,⟨Z752,(R Z4557 u106 106),Z752,Z752⟩,⟨Z1712,(R (R Z5581 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6334,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z169 68),Z3684,(R Z7551 u64 64),(R u68 Z169 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z4912 u15 15) u86 86),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u117 Z1914 117),(R Z5778 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),(R Z6492 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R Z7747 u64 64),(R u1 Z392 1)⟩,⟨Z1316,(R Z5087 u86 86),Z1316,Z1316⟩,⟨Z2068,Z5998,Z2068,Z2068⟩,⟨Z2906,Z6682,Z2906,Z2906⟩⟩,⟨⟨Z595,(R (R Z4301 u60 60) u124 124),Z595,Z595⟩,⟨Z1475,(R (R (R Z5379 u60 60) u106 106) u124 124),Z1475,Z1475⟩,⟨(R u111 Z2322 111),Z6162,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3158,(R Z7036 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3498,Z7349,(R u65 Z24 65)⟩,⟨Z859,Z4598,Z859,Z859⟩,⟨Z1782,(R Z5671 u106 106),Z1782,Z1782⟩,⟨Z2610,Z6378,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z208 65),Z3730,(R Z7604 u64 64),(R u65 Z208 65)⟩,⟨(R u23 Z1130 23),(R Z4954 u15 15),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z1951,Z5812,Z1951,Z1951⟩,⟨(R u53 Z2756 53),Z6533,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4064 u15 15),(R Z7807 u64 64),(R Z466 u14 14)⟩,⟨Z1340,(R Z5140 u86 86),Z1340,Z1340⟩,⟨(R Z2131 u106 106),Z6041,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2928 57),(R Z6792 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z644,(R (R Z4358 u60 60) u124 124),Z644,Z644⟩,⟨(R u32 Z1511 32),Z5423,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u78 Z2384 78),Z6201,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7110,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3579,Z7435,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u23 Z935 23),Z4678,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u4 Z1822 4),Z5703,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6417,Z2663,Z2663⟩⟩,⟨⟨(R Z277 u86 86),Z3783,(R Z7659 u64 64),(R Z277 u86 86)⟩,⟨Z1195,(R Z5001 u15 15),Z1195,Z1195⟩,⟨Z1981,(R (R Z5861 u60 60) u124 124),Z1981,Z1981⟩,⟨(R u53 Z2808 53),(R Z6567 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z525,(R Z4126 u86 86),Z525,Z525⟩,⟨Z1381,(R Z5182 u86 86),Z1381,Z1381⟩,⟨Z2217,Z6078,Z2217,Z2217⟩,⟨Z2946,Z6890,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4412 u60 60) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1566,Z5486,Z1566,Z1566⟩,⟨(R u111 Z2441 111),Z6249,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3325,(R Z7144 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3632,Z7495,(R u4 Z152 4)⟩,⟨(R u4 Z986 4),Z4716,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z5741,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2705,Z6457,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z347 4),Z3823,Z7701,(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R Z5035 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2021 111),Z5962,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2878,Z6630,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4177 u60 60) u86 86) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1406 32),Z5339,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2242,Z6121,Z2242,Z2242⟩,⟨(R u57 Z3014 57),(R Z6970 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z736,Z4508,Z736,Z736⟩,⟨(R u32 Z1617 32),Z5536,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u112 Z2492 112),Z6297,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3376,Z7205,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3469,Z7270,(R u1 Z10 1)⟩,⟨(R u112 (R u78 Z788 78) 112),(R Z4566 u106 106),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1734,Z5586,Z1734,Z1734⟩,⟨Z2577,(R Z6346 u64 64),Z2577,Z2577⟩⟩,⟨⟨(R u68 Z173 68),Z3692,Z7568,(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z4918 u15 15) u60 60) u86 86) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1925,(R Z5785 u106 106),Z1925,Z1925⟩,⟨(R u117 Z2741 117),Z6501,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3879,(R Z7762 u64 64),(R u65 Z421 65)⟩,⟨Z1326,(R Z5100 u86 86),Z1326,Z1326⟩,⟨(R u112 Z2073 112),Z6009,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2910,(R Z6700 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z626 78),Z4308,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1495,(R (R Z5394 u60 60) u124 124),Z1495,Z1495⟩,⟨Z2348,Z6170,Z2348,Z2348⟩,⟨(R Z3182 u64 64),Z7048,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R Z7369 u64 64),(R u65 Z28 65)⟩,⟨Z885,(R (R Z4609 u60 60) u124 124),Z885,Z885⟩,⟨Z1790,(R (R Z5677 u60 60) u124 124),Z1790,Z1790⟩,⟨Z2634,Z6386,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z3737,Z7637,(R u65 Z218 65)⟩,⟨(R u23 Z1137 23),(R (R Z4969 u15 15) u106 106),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1962,(R (R Z5829 u60 60) u124 124),Z1962,Z1962⟩,⟨(R u53 Z2760 53),Z6541,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4088 u15 15),Z7821,(R Z490 u106 106)⟩,⟨Z1347,(R (R Z5149 u86 86) u106 106),Z1347,Z1347⟩,⟨Z2149,Z6050,Z2149,Z2149⟩,⟨(R u121 Z2932 121),Z6820,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4374,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1532 78),Z5446,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u78 Z2394 78),Z6210,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u111 Z3256 111),Z7120,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3587,Z7442,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z964 u87 87),Z4686,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1831 4),Z5707,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,Z6426,Z2672,Z2672⟩⟩,⟨⟨(R Z328 u87 87),Z3792,(R Z7677 u64 64),(R Z328 u87 87)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R Z5011 u15 15),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨(R Z2001 u47 47),Z5868,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2818 53),Z6578,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z535,(R Z4136 u86 86),Z535,Z535⟩,⟨Z1388,(R (R (R Z5187 u60 60) u86 86) u124 124),Z1388,Z1388⟩,⟨(R u111 Z2222 111),Z6094,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2954 57),Z6907,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4473 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1592,(R (R Z5500 u60 60) u124 124),Z1592,Z1592⟩,⟨(R u111 Z2453 111),Z6261,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3337,(R Z7162 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3639,Z7504,(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R (R Z4723 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1865,(R (R Z5750 u60 60) u124 124),Z1865,Z1865⟩,⟨(R Z2716 u124 124),Z6465,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3830,(R Z7711 u64 64),(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z5051 u15 15) u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2042,Z5970,Z2042,Z2042⟩,⟨Z2891,Z6638,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z564 4),(R Z4184 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1441 u96 96),Z5357,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2266 u60 60),Z6129,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z3038 121),(R Z6981 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u111 Z740 111),(R Z4514 u106 106),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R (R Z5548 u60 60) u106 106) u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u112 Z2496 112),Z6305,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3384,(R Z7237 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3473,(R Z7289 u64 64),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4579 u60 60) u106 106) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5662,Z1744,Z1744⟩,⟨Z2598,Z6354,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z180 1),Z3713,Z7578,(R u1 Z180 1)⟩,⟨Z1088,(R Z4940 u15 15),Z1088,Z1088⟩,⟨Z1935,Z5792,Z1935,Z1935⟩,⟨(R u117 Z2747 117),Z6510,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3883,(R Z7781 u64 64),(R u65 Z428 65)⟩,⟨Z1330,(R Z5113 u86 86),Z1330,Z1330⟩,⟨(R u57 Z2086 57),Z6022,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),Z6725,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4314,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1499,(R (R Z5409 u60 60) u124 124),Z1499,Z1499⟩,⟨Z2365,Z6178,Z2365,Z2365⟩,⟨Z3205,Z7077,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R Z7410 u64 64),(R u65 Z32 65)⟩,⟨Z899,Z4634,Z899,Z899⟩,⟨Z1805,(R (R Z5684 u60 60) u124 124),Z1805,Z1805⟩,⟨Z2647,(R Z6398 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R Z249 u14 14),Z3743,Z7644,(R Z249 u14 14)⟩,⟨(R u23 Z1153 23),(R Z4978 u15 15),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1969,(R (R Z5835 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u117 Z2780 117),Z6549,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4109 u15 15) u60 60) u124 124),(R Z7836 u64 64),(R Z514 u15 15)⟩,⟨Z1363,(R (R Z5156 u86 86) u106 106),Z1363,Z1363⟩,⟨Z2157,Z6058,Z2157,Z2157⟩,⟨(R u121 Z2937 121),(R Z6828 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4386,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5465 u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u112 (R u111 Z2431 111) 112),Z6225,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨(R u112 Z3293 112),Z7126,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,(R Z7460 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z969 u87 87),(R (R Z4697 u60 60) u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1837 4),(R Z5715 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2690 u60 60),Z6442,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z333 u87 87),Z3797,(R Z7687 u64 64),(R Z333 u87 87)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R (R (R Z5018 u15 15) u60 60) u106 106) u124 124),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u111 Z2008 111),(R (R Z5872 u60 60) u124 124),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 (R u23 Z2822 23) 53),Z6609,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨Z543,(R (R Z4150 u86 86) u106 106),Z543,Z543⟩,⟨Z1392,(R (R (R Z5191 u60 60) u86 86) u124 124),Z1392,Z1392⟩,⟨(R u111 Z2226 111),Z6102,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2979 121),Z6934,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4479,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5508,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u112 (R u111 Z2484 111) 112),Z6274,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,⟨Z3352,Z7177,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3645,(R Z7511 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),(R (R Z4727 u60 60) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R (R (R Z5758 u60 60) u106 106) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2722 53),Z6474,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3839,Z7723,(R u68 Z371 68)⟩,⟨Z1290,(R Z5073 u86 86),Z1290,Z1290⟩,⟨(R Z2056 u48 48),Z5978,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2897,(R Z6650 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z580 68),Z4266,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5368,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6141,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7000 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u111 Z744 111),Z4538,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u1 Z1663 1),Z5555,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2500 112),Z6314,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3413,Z7246,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z7342 u64 64),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z4586 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u106 106),(R Z5667 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2606,Z6362,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z187 1),Z3725,(R Z7587 u64 64),(R u1 Z187 1)⟩,⟨Z1097,(R (R (R Z4949 u15 15) u60 60) u124 124),Z1097,Z1097⟩,⟨Z1942,Z5802,Z1942,Z1942⟩,⟨(R u117 Z2752 117),Z6525,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z440,(R (R Z3963 u60 60) u124 124),Z7797,Z440⟩,⟨Z1336,(R Z5134 u86 86),Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z6030,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),Z6754,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4336,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1504 32),(R (R Z5415 u60 60) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2377 112),Z6189,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3209,Z7087,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3566,Z7428,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z915 u86 86),Z4644,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1815,(R (R Z5695 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2659,Z6406,Z2659,Z2659⟩⟩,⟨⟨(R Z254 u14 14),Z3776,Z7648,(R Z254 u14 14)⟩,⟨(R u23 Z1186 23),(R Z4996 u15 15),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z1974,Z5856,Z1974,Z1974⟩,⟨(R u117 Z2785 117),Z6561,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4114 u15 15),(R Z7851 u64 64),(R Z519 u15 15)⟩,⟨Z1374,(R (R (R Z5169 u60 60) u86 86) u124 124),Z1374,Z1374⟩,⟨(R Z2210 u47 47),Z6069,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2942 121),(R Z6862 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4406,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1557 32),Z5473,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z6237,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3317,Z7132,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3614,(R Z7482 u64 64),(R u4 Z144 4)⟩,⟨(R u4 Z978 4),Z4704,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R (R Z5729 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2696,Z6453,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z340 4),Z3803,Z7695,(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z5026 u15 15) u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2013,Z5954,Z2013,Z2013⟩,⟨(R u117 Z2843 117),Z6621,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4160 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1396,Z5329,Z1396,Z1396⟩,⟨(R u111 Z2233 111),Z6110,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3010 57),Z6953,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4502 u60 60) u124 124),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1609 32),(R (R Z5529 u60 60) u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u112 (R u111 Z2488 111) 112),(R Z6289 u64 64),(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,⟨Z3359,Z7192,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3671,(R Z7530 u64 64),(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),(R (R Z4906 u15 15) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1907 117),(R (R (R Z5765 u60 60) u106 106) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),Z6486,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3866,(R Z7729 u64 64),(R u68 Z378 68)⟩,⟨Z1302,(R (R Z5078 u86 86) u106 106),Z1302,Z1302⟩,⟨(R u112 Z2064 112),Z5986,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2902,Z6666,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z587 68),Z4280,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,(R Z5373 u106 106),Z1469,Z1469⟩,⟨(R Z2316 u47 47),Z6149,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7021 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z748,Z4548,Z748,Z748⟩,⟨(R u65 Z1698 65),Z5564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6322,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3420,Z7251,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3430,Z7258,(R u1 Z7 1)⟩,⟨Z758,(R Z4558 u106 106),Z758,Z758⟩,⟨Z1723,Z5583,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6341,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z170 68),Z3689,(R Z7556 u64 64),(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),(R (R Z4913 u15 15) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),(R (R (R Z5780 u60 60) u106 106) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),Z6493,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3876,(R Z7753 u64 64),(R u1 Z398 1)⟩,⟨Z1317,(R (R Z5092 u86 86) u106 106),Z1317,Z1317⟩,⟨(R u112 Z2070 112),Z6001,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2907,(R Z6686 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z599,(R (R Z4302 u60 60) u124 124),Z599,Z599⟩,⟨Z1476,(R Z5380 u106 106),Z1476,Z1476⟩,⟨(R u111 Z2334 111),(R Z6165 u64 64),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R Z3179 u64 64),Z7038,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,(R Z7352 u64 64),(R u65 Z25 65)⟩,⟨Z864,Z4600,Z864,Z864⟩,⟨Z1787,Z5672,Z1787,Z1787⟩,⟨Z2611,Z6379,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z212 65),Z3732,(R Z7617 u64 64),(R u65 Z212 65)⟩,⟨(R u23 Z1132 23),(R (R Z4956 u15 15) u106 106),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z1954,(R (R Z5814 u60 60) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2757 53),Z6534,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4076 u15 15),Z7810,(R u78 Z467 78)⟩,⟨Z1341,(R Z5142 u86 86),Z1341,Z1341⟩,⟨Z2140,Z6042,Z2140,Z2140⟩,⟨(R u57 Z2929 57),Z6800,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z645,(R (R Z4360 u60 60) u124 124),Z645,Z645⟩,⟨(R u32 Z1513 32),(R (R Z5428 u60 60) u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2388 112),Z6202,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7112,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3583,Z7438,(R u68 (R u65 Z64 65) 68)⟩,⟨Z941,(R (R Z4682 u60 60) u124 124),Z941,Z941⟩,⟨(R u4 Z1825 4),Z5704,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6418,Z2665,Z2665⟩⟩,⟨⟨Z281,Z3786,Z7663,Z281⟩,⟨(R u32 Z1197 32),(R (R Z5002 u15 15) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1984,Z5862,Z1984,Z1984⟩,⟨(R u53 Z2809 53),(R Z6568 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z526,(R Z4128 u86 86),Z526,Z526⟩,⟨Z1384,(R Z5183 u86 86),Z1384,Z1384⟩,⟨Z2219,Z6082,Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z6891,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4416,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u23 Z1568 23),Z5487,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u111 Z2445 111),Z6250,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3331,Z7146,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3633,Z7501,(R u4 Z153 4)⟩,⟨(R u4 Z987 4),Z4718,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),(R (R Z5744 u60 60) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2713 u124 124),Z6458,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3826,Z7703,(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5044 u15 15) u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2026,Z5965,Z2026,Z2026⟩,⟨(R Z2880 u64 64),Z6633,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4178 u60 60) u86 86) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1418 u60 60),Z5352,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2244,Z6122,Z2244,Z2244⟩,⟨(R u57 Z3015 57),Z6972,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z737,Z4509,Z737,Z737⟩,⟨(R u32 Z1618 32),(R (R Z5539 u60 60) u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u112 Z2493 112),Z6298,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3378,Z7217,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,(R Z7271 u64 64),(R u1 Z11 1)⟩,⟨(R u112 (R u78 Z797 78) 112),(R Z4568 u106 106),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1735,Z5654,Z1735,Z1735⟩,⟨Z2581,Z6349,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z174 68),Z3696,Z7574,(R u68 Z174 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z4919 u15 15) u86 86),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1928,(R (R (R Z5786 u60 60) u106 106) u124 124),Z1928,Z1928⟩,⟨(R u117 Z2742 117),Z6502,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R Z7765 u64 64),(R u65 Z422 65)⟩,⟨Z1327,(R Z5101 u86 86),Z1327,Z1327⟩,⟨(R u112 Z2076 112),Z6010,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2911,(R Z6710 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z627 78),Z4309,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1496,Z5395,Z1496,Z1496⟩,⟨Z2353,Z6173,Z2353,Z2353⟩,⟨Z3183,Z7071,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R Z7387 u64 64),(R u65 Z29 65)⟩,⟨Z887,(R (R Z4610 u60 60) u124 124),Z887,Z887⟩,⟨Z1796,Z5678,Z1796,Z1796⟩,⟨Z2635,Z6393,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z3738,Z7641,(R u65 Z219 65)⟩,⟨(R u23 Z1143 23),(R Z4975 u15 15),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z1963,(R (R Z5832 u60 60) u124 124),Z1963,Z1963⟩,⟨(R u53 Z2761 53),Z6542,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z493,(R Z4092 u15 15),(R Z7822 u64 64),Z493⟩,⟨Z1349,(R (R Z5153 u86 86) u106 106),Z1349,Z1349⟩,⟨Z2151,Z6053,Z2151,Z2151⟩,⟨(R u121 Z2933 121),Z6821,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4378,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1533,(R (R Z5451 u60 60) u124 124),Z1533,Z1533⟩,⟨(R u112 (R u111 Z2428 111) 112),Z6213,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨(R u111 Z3257 111),Z7122,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,(R Z7443 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z966 u87 87),Z4688,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1833 4),(R Z5708 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2678,Z6430,Z2678,Z2678⟩⟩,⟨⟨Z329,Z3793,(R Z7681 u64 64),Z329⟩,⟨(R (R Z1231 u86 86) u87 87),(R (R Z5012 u15 15) u106 106),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2004,(R (R Z5869 u60 60) u124 124),Z2004,Z2004⟩,⟨(R u53 (R u23 Z2819 23) 53),Z6601,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨Z538,(R Z4142 u86 86),Z538,Z538⟩,⟨Z1389,(R Z5188 u86 86),Z1389,Z1389⟩,⟨Z2223,(R Z6098 u64 64),Z2223,Z2223⟩,⟨(R u57 Z2955 57),Z6910,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4474 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1595,(R (R Z5503 u60 60) u124 124),Z1595,Z1595⟩,⟨(R u112 (R u111 Z2481 111) 112),Z6262,(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,⟨Z3339,(R Z7166 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,Z7506,(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),(R (R Z4724 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R (R Z5751 u60 60) u124 124),Z1871,Z1871⟩,⟨(R Z2717 u124 124),Z6466,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3833,(R Z7717 u64 64),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5054 u15 15) u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2052 u48 48),Z5973,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2893,Z6645,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z566 4),(R Z4186 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5359,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6130,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u121 Z3039 121),Z6986,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u111 Z741 111),Z4520,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5549 u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u112 Z2497 112),Z6306,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3385,Z7238,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3475,(R Z7292 u64 64),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4580 u60 60) u106 106) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1750,(R Z5663 u106 106),Z1750,Z1750⟩,⟨Z2600,Z6357,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z181 1),Z3718,Z7579,(R u1 Z181 1)⟩,⟨Z1090,(R Z4941 u15 15),Z1090,Z1090⟩,⟨Z1936,(R (R Z5793 u60 60) u124 124),Z1936,Z1936⟩,⟨(R u117 Z2748 117),Z6513,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3884,(R Z7786 u64 64),(R u65 Z430 65)⟩,⟨Z1331,(R Z5114 u86 86),Z1331,Z1331⟩,⟨(R u57 Z2089 57),(R Z6025 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2918 57),(R Z6730 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4326,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1500,Z5411,Z1500,Z1500⟩,⟨(R (R Z2370 u14 14) u48 48),Z6181,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3206,Z7078,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3538,Z7412,(R u65 Z33 65)⟩,⟨(R Z911 u86 86),Z4636,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1808,Z5685,Z1808,Z1808⟩,⟨Z2648,Z6401,Z2648,Z2648⟩⟩,⟨⟨(R Z250 u14 14),Z3756,Z7645,(R Z250 u14 14)⟩,⟨(R u23 Z1155 23),(R Z4991 u15 15),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1971,(R (R Z5836 u60 60) u124 124),Z1971,Z1971⟩,⟨(R u117 Z2781 117),Z6550,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4110 u15 15) u60 60) u124 124),(R Z7839 u64 64),(R Z515 u15 15)⟩,⟨Z1370,(R Z5161 u86 86),Z1370,Z1370⟩,⟨Z2161,Z6061,Z2161,Z2161⟩,⟨(R u121 Z2938 121),(R Z6838 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4388,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1553,(R Z5469 u106 106),Z1553,Z1553⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6226,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨(R u112 Z3298 112),(R Z7127 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,(R Z7467 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,(R (R Z4698 u60 60) u124 124),Z970,Z970⟩,⟨(R u4 Z1838 4),(R Z5716 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2691 u60 60),(R Z6446 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z334,Z3799,Z7688,Z334⟩,⟨Z1235,(R (R Z5019 u15 15) u106 106),Z1235,Z1235⟩,⟨Z2009,Z5882,Z2009,Z2009⟩,⟨(R u117 Z2833 117),Z6610,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z544,(R Z4154 u86 86),Z544,Z544⟩,⟨Z1393,(R Z5192 u86 86),Z1393,Z1393⟩,⟨(R u111 Z2228 111),Z6105,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2981 121),Z6935,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4480,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1602 u96 96),(R Z5522 u106 106),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6278,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,⟨Z3353,Z7178,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3647,Z7512,(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R (R Z4728 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R Z5759 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2724 53),Z6477,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3841,Z7725,(R u68 Z372 68)⟩,⟨Z1296,(R Z5074 u86 86),Z1296,Z1296⟩,⟨(R u112 Z2058 112),Z5981,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2899,Z6654,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z581 68),(R Z4274 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5370 u60 60) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2295,Z6142,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7005,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z745,Z4540,Z745,Z745⟩,⟨(R u65 Z1689 65),(R (R Z5556 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2506 112),Z6317,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3415,(R Z7247 u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z7344,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4587 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u106 106),(R Z5668 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2607,Z6370,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z202 65),Z3726,Z7595,(R u65 Z202 65)⟩,⟨Z1098,(R Z4950 u15 15),Z1098,Z1098⟩,⟨Z1945,(R (R Z5808 u60 60) u124 124),Z1945,Z1945⟩,⟨Z2753,Z6526,Z2753,Z2753⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4050 u15 15) u86 86),Z7801,(R Z461 u14 14)⟩,⟨Z1337,(R (R (R Z5135 u60 60) u86 86) u124 124),Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z6033,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z6767,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z637,Z4338,Z637,Z637⟩,⟨Z1505,(R (R Z5416 u60 60) u124 124),Z1505,Z1505⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6193,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3211,Z7093,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3568,Z7432,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z916 u86 86),Z4645,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1816,Z5698,Z1816,Z1816⟩,⟨Z2660,Z6409,Z2660,Z2660⟩⟩,⟨⟨Z258,Z3778,Z7650,Z258⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z4997 u15 15),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z1975,(R (R Z5857 u60 60) u124 124),Z1975,Z1975⟩,⟨(R u117 Z2787 117),Z6562,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z520,(R Z4116 u15 15),Z520,Z520⟩,⟨Z1375,(R Z5170 u86 86),Z1375,Z1375⟩,⟨(R Z2212 u47 47),Z6070,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2943 121),(R Z6873 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4409 u60 60) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),(R (R Z5478 u60 60) u124 124),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u112 (R u111 Z2436 111) 112),Z6238,(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3318,(R Z7136 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3615,(R Z7485 u64 64),(R u4 Z145 4)⟩,⟨(R u4 Z980 4),Z4706,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z5730,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2698,Z6454,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z341 4),Z3806,(R Z7696 u64 64),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),(R Z5027 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u111 Z2014 111),Z5957,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2844 117),Z6622,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4166 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1399 32),(R Z5330 u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2234 111),Z6113,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3011 57),(R Z6958 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z732,(R (R Z4503 u60 60) u124 124),Z732,Z732⟩,⟨(R u32 Z1611 32),Z5530,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 (R u111 Z2489 111) 112),(R Z6290 u64 64),(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,⟨Z3372,Z7197,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3675,Z7533,(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),(R (R Z4909 u15 15) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),(R Z5766 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2729 53),(R Z6489 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3868,(R Z7732 u64 64),(R u68 Z379 68)⟩,⟨Z1305,(R Z5080 u86 86),Z1305,Z1305⟩,⟨(R u112 Z2065 112),Z5989,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2903,(R Z6670 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z589 68),Z4282,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1470,(R Z5374 u106 106),Z1470,Z1470⟩,⟨(R Z2318 u47 47),Z6150,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7026 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u111 Z749 111),Z4550,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u65 Z1700 65),Z5565,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6326,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3422,Z7252,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3441,Z7259,(R u1 Z8 1)⟩,⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4559 u106 106),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1724,(R (R Z5584 u60 60) u124 124),Z1724,Z1724⟩,⟨Z2560,Z6342,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z171 68),Z3690,(R Z7566 u64 64),(R u68 Z171 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z4916 u15 15) u86 86),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1919,(R (R (R Z5783 u60 60) u106 106) u124 124),Z1919,Z1919⟩,⟨(R u117 Z2738 117),Z6494,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3877,Z7755,(R u65 Z415 65)⟩,⟨Z1322,(R Z5094 u86 86),Z1322,Z1322⟩,⟨(R u112 Z2071 112),Z6002,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2908,Z6694,Z2908,Z2908⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4303 u60 60) u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1484,(R Z5381 u106 106),Z1484,Z1484⟩,⟨(R u111 Z2336 111),(R Z6166 u64 64),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R Z3180 u64 64),Z7042,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3505,Z7358,(R u65 Z26 65)⟩,⟨Z879,Z4604,Z879,Z879⟩,⟨Z1788,Z5675,Z1788,Z1788⟩,⟨Z2613,Z6381,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3733,(R Z7622 u64 64),(R u65 Z213 65)⟩,⟨(R u23 Z1134 23),(R (R (R Z4963 u15 15) u60 60) u124 124),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1957,(R (R Z5815 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u53 Z2758 53),Z6537,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4080 u15 15),(R Z7811 u64 64),(R u78 Z472 78)⟩,⟨Z1344,(R Z5143 u86 86),Z1344,Z1344⟩,⟨Z2143,Z6046,Z2143,Z2143⟩,⟨(R u121 Z2930 121),(R Z6805 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z651,Z4366,Z651,Z651⟩,⟨(R u32 Z1515 32),Z5429,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6205,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨(R Z3237 u47 47),(R Z7117 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3585,Z7439,(R u68 (R u65 Z65 65) 68)⟩,⟨Z952,(R (R Z4683 u60 60) u124 124),Z952,Z952⟩,⟨(R u4 Z1827 4),(R (R Z5705 u60 60) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,Z6422,Z2666,Z2666⟩⟩,⟨⟨(R u23 Z291 23),Z3787,(R Z7666 u64 64),(R u23 Z291 23)⟩,⟨Z1198,(R (R (R Z5009 u15 15) u60 60) u124 124),Z1198,Z1198⟩,⟨(R Z1998 u47 47),(R (R Z5866 u60 60) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 (R u23 Z2810 23) 53),Z6570,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨Z529,(R Z4130 u86 86),Z529,Z529⟩,⟨Z1385,(R (R (R Z5184 u60 60) u86 86) u124 124),Z1385,Z1385⟩,⟨(R u111 Z2220 111),Z6085,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2952 57),Z6892,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4420,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u23 Z1571 23),(R (R Z5496 u60 60) u124 124),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u111 Z2446 111),Z6253,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3333,(R Z7151 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3635,Z7502,(R u4 Z154 4)⟩,⟨(R u4 Z989 4),(R (R Z4721 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),Z5745,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2714 u124 124),Z6461,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3827,(R Z7704 u64 64),(R u4 Z352 4)⟩,⟨(R u121 Z1274 121),(R Z5046 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨(R Z2881 u64 64),Z6634,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4179 u60 60) u86 86) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1422,(R Z5353 u106 106),Z1422,Z1422⟩,⟨Z2246,Z6125,Z2246,Z2246⟩,⟨(R u121 Z3036 121),Z6976,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u111 Z738 111),Z4510,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u32 Z1620 32),(R Z5543 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u112 Z2494 112),Z6301,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3380,Z7227,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,(R Z7277 u64 64),(R u1 Z12 1)⟩,⟨(R u112 (R u78 Z799 78) 112),(R Z4576 u106 106),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1736,(R (R Z5660 u60 60) u124 124),Z1736,Z1736⟩,⟨Z2582,Z6350,Z2582,Z2582⟩⟩,⟨⟨Z175,Z3710,Z7576,Z175⟩,⟨Z1082,(R (R Z4920 u15 15) u86 86),Z1082,Z1082⟩,⟨Z1931,(R (R (R Z5787 u60 60) u106 106) u124 124),Z1931,Z1931⟩,⟨(R u117 Z2744 117),Z6505,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R Z7768 u64 64),(R u65 Z424 65)⟩,⟨Z1328,(R (R Z5105 u86 86) u106 106),Z1328,Z1328⟩,⟨Z2079,Z6014,Z2079,Z2079⟩,⟨(R u57 Z2914 57),Z6716,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4310,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1497,(R (R Z5405 u60 60) u124 124),Z1497,Z1497⟩,⟨Z2354,Z6174,Z2354,Z2354⟩,⟨Z3199,Z7072,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,(R Z7397 u64 64),(R u65 Z30 65)⟩,⟨Z888,Z4616,Z888,Z888⟩,⟨Z1799,Z5681,Z1799,Z1799⟩,⟨Z2639,Z6394,Z2639,Z2639⟩⟩,⟨⟨Z225,Z3739,(R Z7642 u64 64),Z225⟩,⟨(R u23 Z1146 23),(R (R (R Z4976 u15 15) u60 60) u124 124),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z1965,Z5833,Z1965,Z1965⟩,⟨(R u53 Z2762 53),Z6545,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z503,(R Z4098 u15 15),(R Z7829 u64 64),Z503⟩,⟨Z1351,(R (R (R (R Z5154 u60 60) u86 86) u106 106) u124 124),Z1351,Z1351⟩,⟨Z2152,Z6054,Z2152,Z2152⟩,⟨(R u121 Z2934 121),Z6823,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4380,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1536 78),Z5456,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 (R u111 Z2429 111) 112),Z6214,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3259,Z7123,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,Z7449,(R u4 (R u1 Z91 1) 4)⟩,⟨Z967,Z4690,Z967,Z967⟩,⟨(R u4 Z1834 4),(R Z5712 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2679,Z6434,Z2679,Z2679⟩⟩,⟨⟨(R Z330 u87 87),Z3794,Z7683,(R Z330 u87 87)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R Z5013 u15 15) u106 106),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R u111 Z2005 111),(R (R Z5870 u60 60) u124 124),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2820 53),Z6602,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z540,(R Z4144 u86 86),Z540,Z540⟩,⟨Z1390,(R Z5189 u86 86),Z1390,Z1390⟩,⟨Z2224,(R Z6100 u64 64),Z2224,Z2224⟩,⟨(R u57 Z2956 57),(R Z6916 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4475 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1598,(R (R Z5506 u60 60) u124 124),Z1598,Z1598⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6266,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,⟨Z3341,(R Z7169 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,Z7508,(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R (R Z4725 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),(R Z5755 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2718 u124 124),Z6470,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3835,Z7719,(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5055 u15 15) u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,Z5974,Z2053,Z2053⟩,⟨Z2894,Z6646,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z574 68),(R Z4188 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5360 u60 60) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6137,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u121 Z3040 121),(R Z6991 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z742,Z4524,Z742,Z742⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5550 u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u112 Z2498 112),Z6309,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3386,Z7242,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3488,Z7296,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4584 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),(R Z5664 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2601,Z6358,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z182 1),Z3719,Z7580,(R u1 Z182 1)⟩,⟨Z1093,(R (R Z4942 u15 15) u106 106),Z1093,Z1093⟩,⟨Z1937,Z5794,Z1937,Z1937⟩,⟨(R u117 Z2750 117),Z6514,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3885,(R Z7790 u64 64),(R u65 Z431 65)⟩,⟨Z1334,(R (R Z5128 u86 86) u106 106),Z1334,Z1334⟩,⟨(R u57 Z2095 57),(R Z6026 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2919 57),Z6738,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4330 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1501 32),(R (R Z5412 u60 60) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6185,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3207,(R Z7081 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,Z7423,(R u65 Z34 65)⟩,⟨(R Z913 u86 86),(R (R Z4638 u60 60) u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1813,Z5686,Z1813,Z1813⟩,⟨Z2649,Z6402,Z2649,Z2649⟩⟩,⟨⟨Z251,Z3763,Z7646,Z251⟩,⟨Z1182,(R (R Z4992 u15 15) u106 106),Z1182,Z1182⟩,⟨Z1972,Z5837,Z1972,Z1972⟩,⟨(R u117 Z2782 117),Z6553,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z517,(R (R (R Z4111 u15 15) u60 60) u124 124),(R Z7842 u64 64),Z517⟩,⟨Z1372,(R (R (R Z5162 u60 60) u86 86) u124 124),Z1372,Z1372⟩,⟨Z2189,Z6062,Z2189,Z2189⟩,⟨(R u121 Z2939 121),(R Z6847 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4392,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1554 32),(R (R (R Z5470 u60 60) u106 106) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z6233,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨(R u112 Z3304 112),Z7129,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,(R Z7473 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4700 u60 60) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z5717,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2692 u60 60),Z6449,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z335 4),Z3800,Z7691,(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),(R (R Z5020 u15 15) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2010,Z5914,Z2010,Z2010⟩,⟨(R u117 Z2834 117),Z6613,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z545,(R Z4156 u86 86),Z545,Z545⟩,⟨Z1394,(R (R Z5324 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2230,Z6106,Z2230,Z2230⟩,⟨(R (R Z2998 u106 106) u124 124),Z6940,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z702 78),Z4482,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5523,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u112 (R u111 Z2486 111) 112),Z6285,(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,⟨Z3355,Z7190,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3649,Z7514,(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),Z4730,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),(R Z5760 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2725 53),Z6478,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,(R Z7726 u64 64),(R u68 Z373 68)⟩,⟨Z1299,(R Z5076 u86 86),Z1299,Z1299⟩,⟨Z2059,Z5982,Z2059,Z2059⟩,⟨Z2900,Z6657,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z583 68),(R Z4276 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,Z5371,Z1447,Z1447⟩,⟨Z2302,Z6145,Z2302,Z2302⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7008 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u111 Z746 111),(R (R Z4542 u60 60) u124 124),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u65 Z1692 65),Z5558,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6318,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,Z7249,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7347,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4591,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u106 106),(R (R (R Z5669 u60 60) u106 106) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2608,Z6374,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z206 65),Z3727,(R Z7596 u64 64),(R u65 Z206 65)⟩,⟨Z1100,(R Z4951 u15 15),Z1100,Z1100⟩,⟨Z1947,Z5810,Z1947,Z1947⟩,⟨(R u53 Z2754 53),(R Z6529 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4052 u15 15) u86 86),(R Z7802 u64 64),(R Z462 u14 14)⟩,⟨Z1338,(R Z5137 u86 86),Z1338,Z1338⟩,⟨(R u121 Z2126 121),Z6034,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z6781,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z639,Z4350,Z639,Z639⟩,⟨Z1507,Z5417,Z1507,Z1507⟩,⟨Z2382,Z6194,Z2382,Z2382⟩,⟨(R (R Z3232 u47 47) u64 64),Z7096,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3574,(R Z7433 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,Z4647,Z917,Z917⟩,⟨Z1817,(R (R Z5699 u60 60) u124 124),Z1817,Z1817⟩,⟨Z2661,Z6410,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z263 78),Z3780,(R Z7651 u64 64),(R u78 Z263 78)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R (R (R Z4999 u15 15) u60 60) u124 124),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z1976,Z5859,Z1976,Z1976⟩,⟨Z2806,(R Z6565 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z522,(R Z4118 u15 15),Z522,Z522⟩,⟨Z1376,(R Z5171 u86 86),Z1376,Z1376⟩,⟨(R Z2215 u47 47),Z6074,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2944 121),(R Z6880 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4410 u60 60) u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1560 32),Z5483,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 (R u111 Z2437 111) 112),Z6241,(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3319,Z7138,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3619,(R Z7488 u64 64),(R u4 Z146 4)⟩,⟨(R u4 Z982 4),Z4708,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z5731,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2699,Z6455,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z345 4),Z3808,Z7699,(R u4 Z345 4)⟩,⟨(R u121 Z1265 121),(R (R (R Z5033 u15 15) u60 60) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2016,Z5958,Z2016,Z2016⟩,⟨Z2859,(R Z6625 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z554 4),(R Z4175 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1400 32),(R (R Z5337 u60 60) u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨(R u57 Z3012 57),Z6965,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z733,(R (R Z4504 u60 60) u124 124),Z733,Z733⟩,⟨(R u32 Z1612 32),Z5531,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 (R u111 Z2490 111) 112),Z6293,(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,⟨Z3373,(R Z7201 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3677,(R Z7538 u64 64),(R u68 Z167 68)⟩,⟨Z1018,(R (R Z4910 u15 15) u86 86),Z1018,Z1018⟩,⟨(R u117 Z1911 117),(R Z5767 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2732 53),(R Z6490 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z387,Z3873,Z7737,Z387⟩,⟨Z1310,(R (R (R Z5085 u60 60) u86 86) u124 124),Z1310,Z1310⟩,⟨Z2066,Z5990,Z2066,Z2066⟩,⟨Z2904,Z6674,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z590 68),Z4284,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,(R Z5376 u106 106),Z1471,Z1471⟩,⟨Z2320,Z6154,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7030 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u111 Z750 111),Z4552,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u65 Z1703 65),(R (R Z5574 u60 60) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6329,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,Z7253,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37333 ok37333)
