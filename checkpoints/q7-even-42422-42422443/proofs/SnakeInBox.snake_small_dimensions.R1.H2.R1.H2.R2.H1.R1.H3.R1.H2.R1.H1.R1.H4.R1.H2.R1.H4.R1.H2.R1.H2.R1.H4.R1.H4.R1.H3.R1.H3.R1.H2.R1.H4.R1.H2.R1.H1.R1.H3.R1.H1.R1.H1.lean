import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s37588 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244337) (lf 1044936278686498838) (lf 90117)) (node (lf 88255274414891845003001860) (lf 17046683653) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 119859250413626) (lf 13490512069) (lf 13490512069)) (node (lf 13134604257418382426180) (lf 1130522266477199422) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1253509) (lf 3408225) (lf 6789149504627947126816) (lf 1253509)) (node (lf 59927477755949) (lf 837764092583657516) (lf 59927477755949) (lf 59927477755949)) (node (lf 13624729743) (lf 139653278580836) (lf 13624729743) (lf 13624729743)) (node (lf 7584194637) (lf 6789194529629104635916) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812111379) (lf 11543085061) (lf 936838887815741476) (lf 1812111379)) (node (lf 101716973740181) (lf 125351036895278) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 1022399588314824718) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 7010510423617259749390) (lf 2023635) (lf 2023635))) (node (node (lf 981886983751221386) (lf 102263641554998) (lf 8191291218610912624696) (lf 981886983751221386)) (node (lf 8523341879) (lf 117659824472116) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 1130507970812559392) (lf 14832853197) (lf 14832853197)) (node (lf 17114718431) (lf 990873288056471572) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1335429) (lf 3473723) (lf 7969930271034297679894) (lf 1335429)) (node (lf 1368103) (lf 1080983766262743130) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 9371927876426256826426) (lf 6107521035) (lf 6107521035)) (node (lf 131407277777095) (lf 1022438075651555408) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476770955) (lf 3359083) (lf 8191183119025716002848) (lf 11476770955)) (node (lf 1062944631225090188) (lf 117659287601196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 8412724221582542372950) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980484269) (lf 8191327223218675843084) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182836929063844724740) (lf 1144008872412823596) (lf 8117396146029278461990) (lf 10182836929063844724740)) (node (lf 93696104730989123407855654) (lf 14362001454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 124804502355988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 7674701296663068655630) (lf 16980549861) (lf 16980549861))) (node (node (lf 120957017686156) (lf 9060679734) (lf 127557308121148) (lf 120957017686156)) (node (lf 5570601027) (lf 9298140896832749518900) (lf 5570601027) (lf 5570601027)) (node (lf 8523604055) (lf 1022438072698765348) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 6789095455934860443670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3162439) (lf 8117288053041151606810) (lf 565253)) (node (lf 3288670245) (lf 1144039658738401380) (lf 3288670245) (lf 3288670245)) (node (lf 51132727140365) (lf 13691191372) (lf 51132727140365) (lf 51132727140365)) (node (lf 1049465172316979368) (lf 6124958620587021942796) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11611021453) (lf 3252619) (lf 8117450185926272122912) (lf 11611021453)) (node (lf 11216124826914660876304) (lf 8265123224305089069100) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556937) (lf 9298194960918998990938) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662171696) (lf 7674521152677973508110) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 2214797335) (lf 8926461998) (lf 1044936280431329328) (lf 2214797335)) (node (lf 34638710399003) (lf 119854821228590) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 855766399216762902) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781975) (lf 675621311992741908) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858203) (lf 13690830855) (lf 8191291225207982391364) (lf 6375858203)) (node (lf 112713432342723) (lf 112158239719478) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332689952801) (lf 138000520937520) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178773) (lf 7674566193072293806102) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204807) (lf 3490135) (lf 7969849208440028119066) (lf 204807)) (node (lf 3154468899) (lf 11543101484) (lf 3154468899) (lf 3154468899)) (node (lf 8707854109071898132676) (lf 125358956118106) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056429) (lf 5903651734897633214476) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 3359103) (lf 7010510435711887654948) (lf 5435957261)) (node (lf 12550840499) (lf 98959670804526) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 1022398488668962828) (lf 14698569923) (lf 14698569923)) (node (lf 958563) (lf 6125039686479826386958) (lf 958563) (lf 958563))) (node (node (lf 12416458905) (lf 981883683873701940) (lf 8117504237917893689392) (lf 12416458905)) (node (lf 33539064504365) (lf 12080037940) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245066907) (lf 1022421579353014298) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088513050675347548) (lf 8117306064141126238228) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2885984291) (lf 15033171973) (lf 2885984291) (lf 2885984291)) (node (lf 118210990497987) (lf 1026940568519524406) (lf 118210990497987) (lf 118210990497987)) (node (lf 15101305049) (lf 127558584041528) (lf 15101305049) (lf 15101305049)) (node (lf 3277089) (lf 6789194535126662774806) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155655) (lf 3473717) (lf 990874387568099350) (lf 155655)) (node (lf 99517413499043) (lf 981902375571374166) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399365) (lf 131953878499386) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132901) (lf 1022425980218163268) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1384593) (lf 3514795) (lf 6789194540624220913696) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 7527109346167288709164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845455) (lf 139653412798566) (lf 16040845455) (lf 16040845455)) (node (lf 7315693613) (lf 7969786150348663422988) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 1026915281966759980) (lf 7969849213937586257956) (lf 10134659219)) (node (lf 134702322458773) (lf 12482723886) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 1022413881966198798) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 7010555459613533536270) (lf 2056371) (lf 2056371))) (node (node (lf 10403094669) (lf 117656670355510) (lf 1044956072177795128) (lf 10403094669)) (node (lf 12819308721) (lf 126455917625396) (lf 12819308721) (lf 12819308721)) (node (lf 16980353229) (lf 1022435873407041568) (lf 16980353229) (lf 16980353229)) (node (lf 2089213) (lf 8117423157731438084116) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1335431) (lf 3195197) (lf 8191327228716233981974) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1135026961925505114) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 8855464078357723643962) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266394310) (lf 127558584238160) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624270987) (lf 3285391) (lf 972865486348320800) (lf 13624270987)) (node (lf 34637904994319) (lf 126455380754476) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716465226405969936) (lf 8486529212276024311894) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523751535) (lf 7010429358823966933006) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147957909) (lf 102263507337262) (lf 972868784883204134) (lf 12147957909)) (node (lf 66524279136309) (lf 15435874350) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 1130517865612050452) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023543) (lf 1044939576684560398) (lf 2023543) (lf 2023543))) (node (node (lf 6375612443) (lf 139647037456438) (lf 127558247759932) (lf 6375612443)) (node (lf 13624729795) (lf 9371972909123995729972) (lf 13624729795) (lf 13624729795)) (node (lf 17114603743) (lf 1022418281623388198) (lf 17114603743) (lf 17114603743)) (node (lf 3227913) (lf 7674539171474529533974) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1613957) (lf 3342663) (lf 8191093043734633545754) (lf 1613957)) (node (lf 11879653543) (lf 1144040758250029158) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939107644646129676) (lf 9371954907919625748556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893027) (lf 7674485122781442850828) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3449251) (lf 8191246169420499304480) (lf 1171471)) (node (lf 16174686377) (lf 9298140892434703007788) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579089) (lf 1144034160576233562) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194321) (lf 1044917586451677198) (lf 16175194321) (lf 16175194321))) (node (node (lf 3825410069) (lf 139646903238702) (lf 936845484885508144) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 1144037459110920238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278219) (lf 1022435872735952918) (lf 51133398278219) (lf 51133398278219)) (node (lf 1693419988264583224) (lf 7969687075554907602964) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 6375858191) (lf 1008918475777507404) (lf 1044949476047454278) (lf 6375858191)) (node (lf 8412634141899923931268) (lf 15033172022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332287299617) (lf 1022438073504071728) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293461) (lf 1044923084546768918) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335889) (lf 3277145) (lf 8191327230915257237530) (lf 335889)) (node (lf 3959775243) (lf 1144008871808188460) (lf 3959775243) (lf 3959775243)) (node (lf 8707854107422429315212) (lf 138553095848026) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056431) (lf 7010483400919983849484) (lf 2056431) (lf 2056431))) (node (node (lf 9731956877) (lf 3473791) (lf 7969786163542802956324) (lf 9731956877)) (node (lf 12550824083) (lf 981883680853491758) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 1022408384273760268) (lf 48934106587207) (lf 48934106587207)) (node (lf 974899) (lf 7010483402019495477262) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 1026919677798285319) (lf 8191345257408394657840) (lf 1269787)) (node (lf 1423171021246464044) (lf 7527109350565335220276) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9224371956933029609626) (lf 1022435873004388378) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852565098911132447113276) (lf 6789194534027151147028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013838499) (lf 15301910628) (lf 12013838499) (lf 12013838499)) (node (lf 14430036163) (lf 1135030259721961526) (lf 14430036163) (lf 14430036163)) (node (lf 15101272273) (lf 124808529051708) (lf 15101272273) (lf 15101272273)) (node (lf 3260709) (lf 7305703369191469744150) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286731) (lf 3522871) (lf 7969849206241004863510) (lf 286731)) (node (lf 125905692598437) (lf 1080981567239487574) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638077641) (lf 8043744288718243676218) (lf 15638077641) (lf 15638077641)) (node (lf 9003074085041039229124) (lf 1022439174357893188) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1646761) (lf 3457381) (lf 7674638256163890004000) (lf 1646761)) (node (lf 95119232770189) (lf 8264979109117012951084) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065159822) (lf 16912449656) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175177957) (lf 936825693676208140) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 1080958477629521964) (lf 1044956070835617828) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1135009369000722478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1130525561790906382) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 8191147080333092323342) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832378005) (lf 123154228576310) (lf 990896377800671292) (lf 14832378005)) (node (lf 1564833) (lf 139650057355316) (lf 1564833) (lf 1564833)) (node (lf 69825498701915) (lf 1022439171941974048) (lf 69825498701915) (lf 69825498701915)) (node (lf 2072801) (lf 7969930269934786052116) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1597579) (lf 3326269) (lf 1044957169407737878) (lf 1597579)) (node (lf 1035920284480454790) (lf 123154228772960) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 1144016568390189114) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404901) (lf 1130525566756962392) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1155085) (lf 3457393) (lf 7231979448788838760480) (lf 1155085)) (node (lf 1450033) (lf 139649520484396) (lf 1450033) (lf 1450033)) (node (lf 15101206733) (lf 1080981566367072342) (lf 15101206733) (lf 15101206733)) (node (lf 8523735087) (lf 5682272792713718054926) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838921751) (lf 117656804573230) (lf 8117423167627042734118) (lf 5838921751)) (node (lf 11511025036863824265240) (lf 17046683694) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438467608) (lf 1130525562193559572) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147447) (lf 8117540248023215046670) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128783) (lf 981886982408585274) (lf 8117504245614475083838) (lf 4228128783)) (node (lf 1613893) (lf 1135006070466347060) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 1022425978204897318) (lf 17114587351) (lf 17114587351)) (node (lf 3178765) (lf 1044919786011836438) (lf 3178765) (lf 3178765)))) (node (node (node (lf 319495) (lf 3211601) (lf 7010555466210603302938) (lf 319495)) (node (lf 12416524453) (lf 138547525812344) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323589) (lf 123159664394326) (lf 130306155323589) (lf 130306155323589)) (node (lf 909387) (lf 5903633720499123699724) (lf 909387) (lf 909387))) (node (node (lf 79174434898054) (lf 3219847) (lf 8191291205416773091360) (lf 79174434898054)) (node (lf 3691421747) (lf 9371954890327439704108) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 9372081019704308629600) (lf 5839151171) (lf 5839151171)) (node (lf 16175177937) (lf 6789095451536813932558) (lf 16175177937) (lf 16175177937))) (node (node (lf 5973155865) (lf 918833289090400308) (lf 127555160473648) (lf 5973155865)) (node (lf 105015911276699) (lf 1135033558256893998) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961290) (lf 127558583762966) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007707) (lf 720657308266528788) (lf 1007707) (lf 1007707))) (node (node (lf 1297089471455625232) (lf 1135019265344110668) (lf 8191327260602071187536) (lf 1297089471455625232)) (node (lf 1630279) (lf 16912449590) (lf 1630279) (lf 1630279)) (node (lf 12986944728738332016672) (lf 124806918275128) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277079) (lf 6494001593950499291158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3440987) (lf 6789140497428692369440) (lf 598057)) (node (lf 12550758563) (lf 7896017206044386557996) (lf 12550758563) (lf 12550758563)) (node (lf 14027415695) (lf 131956428636256) (lf 14027415695) (lf 14027415695)) (node (lf 1859755) (lf 8117288045344570212364) (lf 1859755) (lf 1859755))) (node (node (lf 10805715085) (lf 1105925) (lf 7010591500505180471332) (lf 10805715085)) (node (lf 33538930286629) (lf 1135006070465789998) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232641372183) (lf 1022421578413490188) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 8117288046444081840142) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426299748362) (lf 98964972961844) (lf 990893079265771576) (lf 10404369013426299748362)) (node (lf 34638576148527) (lf 8264979113515059462196) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555817037) (lf 127558583795738) (lf 53332555817037) (lf 53332555817037)) (node (lf 2089087) (lf 7010591491709087449108) (lf 2089087) (lf 2089087))) (node (node (lf 8338730055520019054755) (lf 16107217008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 126451891093558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8302034753247350751392) (lf 124809334456380) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3227943) (lf 8191147084731138834454) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3309881) (lf 7674728322658879438870) (lf 548899)) (node (lf 8412490009117514285188) (lf 1144031962157006934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5167996995) (lf 8265123232001670463546) (lf 5167996995) (lf 5167996995)) (node (lf 1892455) (lf 1022438074980466758) (lf 1892455) (lf 1892455))) (node (node (lf 1812045835) (lf 3408231) (lf 828750296393383968) (lf 1812045835)) (node (lf 792728653582860428) (lf 112161729380396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 8412697199984778100822) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980484325) (lf 8191237151226128269324) (lf 16980484325) (lf 16980484325))) (node (node (lf 7748434236364146507923) (lf 1135001673023848492) (lf 1044931881713664038) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 1008918473160097838) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 1022407285298987028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131061) (lf 972855590743670798) (lf 8121131061) (lf 8121131061))) (node (node (lf 990879889287708812) (lf 126452897726518) (lf 999907975236206652) (lf 990879889287708812)) (node (lf 1450145) (lf 9371909858729212428340) (lf 1450145) (lf 1450145)) (node (lf 8523620447) (lf 1022413883442593828) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 8191345242015231868948) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7010483408616565243930) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1080989263820882020) (lf 1384489) (lf 1384489)) (node (lf 51132727140427) (lf 123158993305676) (lf 51132727140427) (lf 51132727140427)) (node (lf 132506789388457) (lf 127558584336476) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887797121270329483268) (lf 3391859) (lf 8117423164328507850784) (lf 9887797121270329483268)) (node (lf 62125695672361) (lf 8855401020266358947884) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948553) (lf 9298167939321234718810) (lf 16174948553) (lf 16174948553)) (node (lf 1958119) (lf 6789077437138304417806) (lf 1958119) (lf 1958119))) (node (node (lf 117657945956486) (lf 123154362794030) (lf 8191345251910836518950) (lf 117657945956486)) (node (lf 12416622761) (lf 1135024762163740718) (lf 12416622761) (lf 12416622761)) (node (lf 123159866687688) (lf 1130491477466808342) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986798647) (lf 1044956069359222798) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228079639) (lf 102263642062906) (lf 1044953873557159998) (lf 4228079639)) (node (lf 11953832472922519257092) (lf 102262634922038) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690051153) (lf 1022418282294476848) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293453) (lf 6789122477532624715798) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3342675) (lf 855768595756974106) (lf 1368199)) (node (lf 15637881001) (lf 1144052852877934716) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323533) (lf 14362280022) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 7231799293808627335180) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 3441021) (lf 1044953871543894048) (lf 3288473615)) (node (lf 3691405347) (lf 1080958476622889004) (lf 3691405347) (lf 3691405347)) (node (lf 12470404365078690807826) (lf 9372026979807314968678) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 132506789224625) (lf 7969687072256372719630) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563877015) (lf 963869285229969460) (lf 8191210149419573297200) (lf 14563877015)) (node (lf 1126004372998078618) (lf 138546787581998) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825607806998102042) (lf 1022408385213284378) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056411) (lf 8191075026037589147668) (lf 2056411) (lf 2056411))) (node (node (lf 1843361) (lf 14630469637) (lf 8191345279398627213400) (lf 1843361)) (node (lf 98531217821732469624815622) (lf 1035945568885194806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321433) (lf 1022438074040942648) (lf 15101321433) (lf 15101321433)) (node (lf 3490079) (lf 7674593214670058078230) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1253511) (lf 3195229) (lf 7305649331493499338784) (lf 1253511)) (node (lf 26941055131685) (lf 8486313016404165951532) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845521) (lf 126459138850916) (lf 16040845521) (lf 16040845521)) (node (lf 9224444023323630321834) (lf 7674584201973245181964) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14027202705) (lf 810742494416699399) (lf 8191183121224739258404) (lf 14027202705)) (node (lf 33538661720085) (lf 442414) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215052822) (lf 1022438071088152588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007251) (lf 738668408241160206) (lf 2007251) (lf 2007251))) (node (node (lf 14698111115) (lf 1144013270325116980) (lf 8117423177522647384120) (lf 14698111115)) (node (lf 69823216705583) (lf 112162266251316) (lf 69823216705583) (lf 69823216705583)) (node (lf 1567305453124927564) (lf 1022418281220735008) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 14093884496544365527102) (lf 1044936278552281108) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 55528894308389) (lf 1106040) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 139646433427510) (lf 5973286983) (lf 5973286983)) (node (lf 1892579) (lf 1022424880303865918) (lf 1892579) (lf 1892579)) (node (lf 3359023) (lf 7674674279463350894614) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 855766396733718550) (lf 155653)) (node (lf 88255274414894044227608580) (lf 17046741118) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027399367) (lf 123157785346106) (lf 14027399367) (lf 14027399367)) (node (lf 13134604257418382426148) (lf 1022438074443595838) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1384581) (lf 3440993) (lf 7010510433512864399392) (lf 1384581)) (node (lf 33538124849165) (lf 11543167020) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966939791) (lf 131956831289446) (lf 14966939791) (lf 14966939791)) (node (lf 7584194605) (lf 792710504258076684) (lf 7584194605) (lf 7584194605))) (node (node (lf 3422724115) (lf 11543814188) (lf 972867685371576356) (lf 3422724115)) (node (lf 99517816152213) (lf 8053506094) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 1022401787338113038) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 8117315068041846112270) (lf 2023603) (lf 2023603))) (node (node (lf 10805797013) (lf 112159246352438) (lf 8117540271112959230008) (lf 10805797013)) (node (lf 8523341871) (lf 119858847760436) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 1022424878290599968) (lf 16980353243) (lf 16980353243)) (node (lf 17114718399) (lf 999880487445430292) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1597573) (lf 3506491) (lf 8117504223624242528278) (lf 1597573)) (node (lf 30239724199971) (lf 1080983766396960858) (lf 30239724199971) (lf 30239724199971)) (node (lf 1679563) (lf 8855446063959214129210) (lf 1679563) (lf 1679563)) (node (lf 135805324288199) (lf 1130524466708447312) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13624254603) (lf 3391851) (lf 855771894291857440) (lf 13624254603)) (node (lf 1062946280693858444) (lf 119858310889516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192721) (lf 8486511197877514797142) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906480301) (lf 8191345237617185357836) (lf 15906480301) (lf 15906480301))) (node (node (lf 1243022086067363844) (lf 98964972404782) (lf 8191183122324250886182) (lf 1243022086067363844)) (node (lf 93696104730989123407855638) (lf 14630469678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1022421578950361108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 7969849201842958352398) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214813719) (lf 138547391594550) (lf 990910671452045372) (lf 2214813719)) (node (lf 13356277955) (lf 9371927873127721943092) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195735) (lf 1022439172210409508) (lf 123710025195735) (lf 123710025195735)) (node (lf 3383707) (lf 693636810013884438) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3211591) (lf 8191075029336124031002) (lf 1155205)) (node (lf 3825541157) (lf 1080990363332509798) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 138552156323916) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110232232) (lf 6493893502061884063756) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13758505101) (lf 3375481) (lf 8191237162221244547104) (lf 13758505101)) (node (lf 11879686313) (lf 8486484153190006341676) (lf 11879686313) (lf 11879686313)) (node (lf 132505178579145) (lf 9371981937213971415130) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 7969669057857863204878) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410071) (lf 9060679726) (lf 855780690384879664) (lf 3825410071)) (node (lf 33539064422427) (lf 1135026961187029038) (lf 33539064422427) (lf 33539064422427)) (node (lf 123159866572952) (lf 1022424877619511318) (lf 123159866572952) (lf 123159866572952)) (node (lf 139654554501334) (lf 7010438369321756573716) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 4228046863) (lf 13691314252) (lf 8191327254005001420868) (lf 4228046863)) (node (lf 125907840311491) (lf 1144026463994478646) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332555800657) (lf 1022424879364341808) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195157) (lf 7969714098252183502870) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598023) (lf 3178841) (lf 8117423161029972967450) (lf 598023)) (node (lf 3959808043) (lf 963864884029014060) (lf 3959808043) (lf 3959808043)) (node (lf 8117504253868195217548) (lf 126458467762266) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941707) (lf 8191048000041778364428) (lf 1941707) (lf 1941707))) (node (node (lf 3288604689) (lf 3383707) (lf 6789194542823244169252) (lf 3288604689)) (node (lf 12148170915) (lf 837768490630152238) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1022401787203895308) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 6493974567954688507918) (lf 958547) (lf 958547))) (node (node (lf 14563942553) (lf 1008905281503756340) (lf 8191291214212866113584) (lf 14563942553)) (node (lf 68723570860085) (lf 1026919677798301748) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245001371) (lf 1022424877887946778) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020088513050675347516) (lf 8191093040436098662420) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3422855203) (lf 15033475168) (lf 3422855203) (lf 3422855203)) (node (lf 127007083520195) (lf 119854821228598) (lf 127007083520195) (lf 127007083520195)) (node (lf 123709890961569) (lf 124807320944700) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178789) (lf 792716001816215574) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286727) (lf 3408183) (lf 999881586957058070) (lf 286727)) (node (lf 125905692565667) (lf 1008923973335646294) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270277) (lf 12483231802) (lf 14564270277) (lf 14564270277)) (node (lf 134705812644037) (lf 1022431477776384068) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1646737) (lf 3375461) (lf 792721499374354464) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 102266124582956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978771065159878) (lf 16107110512) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8389501005) (lf 8191147079233580695564) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403094675) (lf 1035922479140667399) (lf 8191210142822503530532) (lf 10403094675)) (node (lf 828761849185206420) (lf 1026922976333217838) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415255) (lf 124804099702798) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 7674638246268285353998) (lf 1859795) (lf 1859795))) (node (node (lf 14832328853) (lf 117656804573238) (lf 891817184522125372) (lf 14832328853)) (node (lf 12819308705) (lf 131953475846196) (lf 12819308705) (lf 12819308705)) (node (lf 1135030266232520908) (lf 1130522264463933472) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2089201) (lf 8191210134026410508308) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1597575) (lf 3244349) (lf 1044953870872805398) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1144034161180262490) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 9371972912422530613306) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266394278) (lf 1022438076188426328) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476885643) (lf 3375473) (lf 990879885126238240) (lf 11476885643)) (node (lf 34637770711055) (lf 131952938975276) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716473473078755344) (lf 9371972927815693402198) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584210991) (lf 7674512145478718750734) (lf 7584210991) (lf 7584210991))) (node (node (lf 810731505810817156) (lf 1089582) (lf 990883183661121574) (lf 810731505810817156)) (node (lf 66524279136297) (lf 16107044910) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882073) (lf 1022435872601735188) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523817079) (lf 7969930266636251168782) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214780943) (lf 918836587625283642) (lf 8191237178713918963774) (lf 2214780943)) (node (lf 14161600707) (lf 1035926878395613236) (lf 14161600707) (lf 14161600707)) (node (lf 14967070935) (lf 124805710315558) (lf 14967070935) (lf 14967070935)) (node (lf 3260681) (lf 7969687076654419230742) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3440973) (lf 6494001596149522546714) (lf 1105927)) (node (lf 12416524455) (lf 1135039056419192944) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082829) (lf 1144026463994839116) (lf 114912724082829) (lf 114912724082829)) (node (lf 893003) (lf 8117206980551277395980) (lf 893003) (lf 893003))) (node (node (lf 3154255887) (lf 3473785) (lf 1044943975939096608) (lf 3154255887)) (node (lf 16174686353) (lf 9371927868729675431980) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 9372081016405773746266) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194289) (lf 5903651735997144842254) (lf 16175194289) (lf 16175194289))) (node (node (lf 5972893717) (lf 139647037456430) (lf 972874282441343024) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 125352379449390) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398278171) (lf 1022438071759241238) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496543863466033208) (lf 8191048004439824875540) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10551960982613844508694) (lf 1035940073541779532) (lf 8191327255104513048646) (lf 10551960982613844508694)) (node (lf 1026930679425286276) (lf 15301640246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12986944728738600517712) (lf 1022439173015715888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326229) (lf 738672806287671318) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598033) (lf 3342681) (lf 8191345245313766752282) (lf 598033)) (node (lf 11611234467) (lf 810742494550982700) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 139652607492186) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 7231844329804901122060) (lf 1958091) (lf 1958091))) (node (node (lf 10805715087) (lf 3506559) (lf 8191147092427720228900) (lf 10805715087)) (node (lf 1482805) (lf 1008905279020367918) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 1022413881831981068) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 7305631307199385174030) (lf 811091) (lf 811091))) (node (node (lf 6107127827) (lf 1035926877187244039) (lf 855785088431390776) (lf 6107127827)) (node (lf 1423205656064114740) (lf 102266661453876) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 9224362949183415074970) (lf 1130522264061280282) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16980549853) (lf 792714902304587796) (lf 16980549853) (lf 16980549853))) (node (node (lf 11476983971) (lf 15301927012) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 1144037459110920246) (lf 15503777987) (lf 15503777987)) (node (lf 123709622460577) (lf 138002668585020) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309861) (lf 7674638250666331865110) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3211577) (lf 8117423158830949711894) (lf 548875)) (node (lf 125906229469349) (lf 1080981567373705302) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638143177) (lf 8412679170193105797178) (lf 15638143177) (lf 15638143177)) (node (lf 9003074085041039229092) (lf 127558584139844) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7379454317793767374980) (lf 3506533) (lf 7969786161343779700768) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 8855274919476792344620) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065127054) (lf 17046683768) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16980517101) (lf 972854491232043020) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161207443) (lf 94566926450732) (lf 792724797909237798) (lf 14161207443)) (node (lf 1098977826827436180) (lf 1144016568389681198) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068487) (lf 127558583697422) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 7010591488410552565774) (lf 2007157) (lf 2007157))) (node (node (lf 14832377997) (lf 123154362794038) (lf 999903577189630012) (lf 14832377997)) (node (lf 12416589985) (lf 8043744285419708792884) (lf 12416589985) (lf 12416589985)) (node (lf 6510338139) (lf 1130525562998865952) (lf 6510338139) (lf 6510338139)) (node (lf 1974497) (lf 8191291198819703324692) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1335443) (lf 3350935) (lf 6493974574551758274586) (lf 1335443)) (node (lf 1035920284480454790) (lf 1135030260460388448) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504331) (lf 9372080998813587701818) (lf 14698504331) (lf 14698504331)) (node (lf 128108608659657) (lf 127558584303704) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 7305766425083811184672) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 8043744281021662281772) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948557) (lf 9298239994716249522262) (lf 16174948557) (lf 16174948557)) (node (lf 16175194343) (lf 5903633721598635327502) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546404981246148614) (lf 119855693643822) (lf 8191210143922015158310) (lf 84023517546404981246148614)) (node (lf 11511308765289750364184) (lf 1008923970718318638) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 103972048137830297584074776) (lf 127558583746580) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800679) (lf 8191327224318187470862) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375612431) (lf 1026922978548154426) (lf 8191291221909447508030) (lf 6375612431)) (node (lf 55530236715075) (lf 9372080995515052818484) (lf 55530236715075) (lf 55530236715075)) (node (lf 1144037465621479638) (lf 1022438072832983078) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195149) (lf 6051252714582900473878) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3244369) (lf 8191147086930162090010) (lf 581639)) (node (lf 15637749925) (lf 139646903238776) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 125358687682646) (lf 114912724033677) (lf 114912724033677)) (node (lf 909355) (lf 6493929530858903093260) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 3375485) (lf 1044949473497317408) (lf 1187857)) (node (lf 3959857203) (lf 8855464070661142249516) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 9371981942711529554020) (lf 5839151123) (lf 5839151123)) (node (lf 16175177905) (lf 7010456380421731205134) (lf 16175177905) (lf 16175177905))) (node (node (lf 10268893333) (lf 12080685108) (lf 7674701315354766327856) (lf 10268893333)) (node (lf 105015911211163) (lf 1144040757645852718) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961242) (lf 1022405086678351898) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007675) (lf 7010483405318030360596) (lf 1007675) (lf 1007675))) (node (node (lf 1319065) (lf 1144026464598868044) (lf 1044953874765119568) (lf 1319065)) (node (lf 56630687883331) (lf 17046683702) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025212121) (lf 1022424879901212728) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326231) (lf 747680005542428694) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760605869320014184452) (lf 3473755) (lf 738678303845810208) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 8043591158634331406380) (lf 12550758539) (lf 12550758539)) (node (lf 14966988999) (lf 15033368672) (lf 14966988999) (lf 14966988999)) (node (lf 2056395) (lf 8191075021639542636556) (lf 2056395) (lf 2056395))) (node (node (lf 11879456909) (lf 117656804573189) (lf 7674674287159932289060) (lf 11879456909)) (node (lf 33538930286613) (lf 1144013269854748718) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151174) (lf 1022424876948422668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 8191075022739054264334) (lf 2023669) (lf 2023669))) (node (node (lf 12550627475) (lf 1135006071070359604) (lf 999900278654730296) (lf 12550627475)) (node (lf 4228341815) (lf 8855274923874838855732) (lf 4228341815) (lf 4228341815)) (node (lf 68725987057755) (lf 1022407286104293408) (lf 68725987057755) (lf 68725987057755)) (node (lf 14093884496544902529118) (lf 7674674278363839266836) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351717) (lf 16107044871) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1144040757645852726) (lf 1646665) (lf 1646665)) (node (lf 827491) (lf 124809468690492) (lf 827491) (lf 827491)) (node (lf 3440941) (lf 1044931880639922198) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 8117450180428713984022) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1008926172358901850) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 8412697184591615311930) (lf 6107537483) (lf 6107537483)) (node (lf 13208400242012121219142) (lf 127558584156230) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1812062219) (lf 3424615) (lf 7010591498306157215776) (lf 1812062219)) (node (lf 1062946280693907620) (lf 8043699245025388494892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 8855419057754612645974) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676941) (lf 1044942875085275148) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 1135001672419213319) (lf 828753594928267302) (lf 1220629)) (node (lf 34638441930775) (lf 1080976068271767598) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 1022408384810631188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566565) (lf 990869989521588238) (lf 8389566565) (lf 8389566565))) (node (node (lf 120957017735316) (lf 131950321729590) (lf 972891874627551292) (lf 120957017735316)) (node (lf 104465954111648) (lf 8265123228703135580212) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364451415) (lf 1022418281489170468) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227907) (lf 1044956069761875988) (lf 3227907) (lf 3227907)))) (node (node (node (lf 106501) (lf 3227973) (lf 7305631313796454940698) (lf 106501)) (node (lf 2751782949) (lf 125353252028516) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 125358016593996) (lf 51132727140421) (lf 51132727140421)) (node (lf 1080992019110461640) (lf 127558584352862) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11610988683) (lf 3424627) (lf 8191210140623480274976) (lf 11610988683)) (node (lf 11215841098488869093392) (lf 963864886311043116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16175079633) (lf 9371954915616207143002) (lf 16175079633) (lf 16175079633)) (node (lf 2089199) (lf 675618013457858574) (lf 2089199) (lf 2089199))) (node (node (lf 117657878806662) (lf 126452897726510) (lf 1044956070969835558) (lf 117657878806662)) (node (lf 12416622745) (lf 1144031961552699438) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 1022408384944848918) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 1044957168870866958) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375563287) (lf 1135009369605242938) (lf 8191345265104976052286) (lf 6375563287)) (node (lf 97926681079912863791333380) (lf 1135009369000722486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690051105) (lf 96763667513392) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326221) (lf 720658407778156566) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3359063) (lf 972862187813437466) (lf 1630343)) (node (lf 1400875) (lf 810742494416715820) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 138552827412566) (lf 130306960629957) (lf 130306960629957)) (node (lf 109412288176133264657432618) (lf 7674521151578461880332) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 3473789) (lf 8191345248612301635616) (lf 5435957263)) (node (lf 3691405331) (lf 1135001672419835948) (lf 3691405331) (lf 3691405331)) (node (lf 14698602707) (lf 9372081023002843512934) (lf 14698602707) (lf 14698602707)) (node (lf 16174948529) (lf 8117261024846317568014) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805780629) (lf 963869285364187188) (lf 7674737344151785357360) (lf 10805780629)) (node (lf 1126004372998013082) (lf 139646433427502) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610379350227) (lf 1022413882771505178) (lf 122610379350227) (lf 122610379350227)) (node (lf 2056379) (lf 6493992585651732906004) (lf 2056379) (lf 2056379))) (node (node (lf 15100813457) (lf 14630821978) (lf 1044956074325278808) (lf 15100813457)) (node (lf 12027736550504451858438) (lf 1080981565829988406) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15101321425) (lf 999900278990553144) (lf 15101321425) (lf 15101321425)) (node (lf 3522847) (lf 8117315072439892623382) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1384583) (lf 3277149) (lf 7969732118148251156512) (lf 1384583)) (node (lf 33538393350181) (lf 8855247897879028072492) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966988943) (lf 131956697071716) (lf 14966988943) (lf 14966988943)) (node (lf 1941613) (lf 7969732107153134878732) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850316) (lf 94566925910060) (lf 1044936279626022948) (lf 7674638256168252850316)) (node (lf 93091568025198314593337380) (lf 117653515976750) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038389123694614) (lf 1022439170599796748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007219) (lf 7010501416418004992014) (lf 2007219) (lf 2007219))) (node (node (lf 14698373275) (lf 1144013269854748679) (lf 8191210153817619808312) (lf 14698373275)) (node (lf 8523341883) (lf 8043699249423435006004) (lf 8523341883) (lf 8523341883)) (node (lf 1567320846489067596) (lf 124805307662368) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 115457101795695841518534718) (lf 855765297222090772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894341157) (lf 16912449541) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 1144052852273938486) (lf 5436416069) (lf 5436416069)) (node (lf 1859779) (lf 1022431477373730878) (lf 1859779) (lf 1859779)) (node (lf 3457327) (lf 7969822184643240591382) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 936831191234347030) (lf 548869)) (node (lf 99517145063587) (lf 17046683655) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564270279) (lf 125356808634426) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076771388835266596) (lf 1130525565012131902) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1646725) (lf 3473761) (lf 8191102054232423186464) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 1135001672419295276) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966907023) (lf 15436021862) (lf 14966907023) (lf 14966907023)) (node (lf 8389501029) (lf 7010555458514021908492) (lf 8389501029) (lf 8389501029))) (node (node (lf 5570207763) (lf 11543085063) (lf 990882084149493796) (lf 5570207763)) (node (lf 101716973625493) (lf 138546787041326) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 1022405085873045518) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 8191102044336818536462) (lf 2056419) (lf 2056419))) (node (node (lf 10805797005) (lf 1089590) (lf 8191327247407931654200) (lf 10805797005)) (node (lf 17114325179) (lf 123157382692916) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 1022431475360464928) (lf 15101305037) (lf 15101305037)) (node (lf 17114587327) (lf 127553281425428) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1138823) (lf 3522875) (lf 8191291199919214952470) (lf 1138823)) (node (lf 56628540203047) (lf 119855693889626) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 9298167921729048674362) (lf 13758980291) (lf 13758980291)) (node (lf 135805324288167) (lf 1022439175163199568) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403045515) (lf 3441003) (lf 891800691847692320) (lf 10403045515)) (node (lf 34637904994343) (lf 123156845821996) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396716473473078755400) (lf 8855446079352376918102) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 5534689832924518449166) (lf 1957999) (lf 1957999))) (node (node (lf 10268876947) (lf 98965106622510) (lf 1044936279760240678) (lf 10268876947)) (node (lf 93696104730988573316399126) (lf 15033172014) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 1022424877485293588) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 8117423154432903200782) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214813711) (lf 138547525812278) (lf 999917870841004092) (lf 2214813711)) (node (lf 13624713411) (lf 9298167918430513791028) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 127558583877668) (lf 15101321435) (lf 15101321435)) (node (lf 3178761) (lf 7010456384819777716246) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3227975) (lf 1044923084815204378) (lf 1220741)) (node (lf 3825606697) (lf 1135033558995271782) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114947140) (lf 139651667968076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992018976014504) (lf 639588116927201292) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13758734477) (lf 3408249) (lf 7674737335355692335136) (lf 13758734477)) (node (lf 11879686289) (lf 8855419034664868462636) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353741) (lf 9372026973210245202010) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792661942320) (lf 8117243010447808053262) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5972893719) (lf 138547391594542) (lf 882802288551755824) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 1144034160575987758) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 1022431474689376278) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 7969669061156398088212) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6375530511) (lf 963882479503720524) (lf 1044953873959813188) (lf 6375530511)) (node (lf 125907840344261) (lf 14362001462) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332555800609) (lf 1022431476434206768) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227925) (lf 8117288050842128351254) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598021) (lf 3211609) (lf 8191210137324945391642) (lf 598021)) (node (lf 3154468875) (lf 94566053429292) (lf 3154468875) (lf 3154468875)) (node (lf 8707800064226900869260) (lf 131956025983066) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941675) (lf 6493974566855176880140) (lf 1941675) (lf 1941675))) (node (node (lf 5436088337) (lf 3408255) (lf 792723698397610020) (lf 5436088337)) (node (lf 12148170899) (lf 12080021550) (lf 12148170899) (lf 12148170899)) (node (lf 981902380672499858) (lf 1022405085738827788) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958515) (lf 6789122473134578204686) (lf 958515) (lf 958515))) (node (node (lf 14564139161) (lf 1008905279020367879) (lf 8117540266714912718896) (lf 14564139161)) (node (lf 68723570860077) (lf 1135006070465806388) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029675210) (lf 1022431474957811738) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020088513050675216444) (lf 1044925283435839508) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11208532131) (lf 15033171975) (lf 11208532131) (lf 11208532131)) (node (lf 14430052551) (lf 1135026961187029046) (lf 14430052551) (lf 14430052551)) (node (lf 15101305041) (lf 138001460478012) (lf 15101305041) (lf 15101305041)) (node (lf 3195173) (lf 7010555464011580047382) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 7231979443291280621590) (lf 548871)) (node (lf 125906229436579) (lf 1026938371845161046) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 138550948364346) (lf 15638012101) (lf 15638012101)) (node (lf 134705812644005) (lf 1022435875822960708) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1384601) (lf 3391845) (lf 7010555469509138186272) (lf 1384601)) (node (lf 97318390292645) (lf 7896044227642150830124) (lf 97318390292645) (lf 97318390292645)) (node (lf 999913480043151502) (lf 138554572243056) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8389500973) (lf 1044931879968833548) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161191059) (lf 1080958477495304236) (lf 8117540260117842952228) (lf 14161191059)) (node (lf 1098979476296319140) (lf 1080966172666970158) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122609976631495) (lf 1022424877082640398) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 7969786151448175050766) (lf 1859763) (lf 1859763))) (node (node (lf 14832328845) (lf 119855693643830) (lf 936853181466918972) (lf 14832328845)) (node (lf 1564857) (lf 12080578612) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1022438072430329888) (lf 1826911) (lf 1826911)) (node (lf 2089185) (lf 1044939577087213588) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1204363) (lf 3277117) (lf 8191345243114743496726) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 1035951068658057312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1794251) (lf 9372026955618059157562) (lf 1794251) (lf 1794251)) (node (lf 8781695141208057757862) (lf 1130524467245318232) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624369291) (lf 3408241) (lf 999887084515196960) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 11543707692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716473473078722576) (lf 1035945570093285462) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523735143) (lf 7969660050658608447502) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 1105966) (lf 7674701309857208188966) (lf 1237015)) (node (lf 66524279136281) (lf 983086) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769417) (lf 1022438071625023508) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147495) (lf 8117504219226196017166) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128791) (lf 12483338298) (lf 7969885257028256448574) (lf 4228128791)) (node (lf 14161633475) (lf 9298194940028278063156) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612375) (lf 1022421580158320678) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293449) (lf 8117261029244364079126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3457357) (lf 7010510430214329516058) (lf 122887)) (node (lf 15637749927) (lf 1135039056553410672) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849485) (lf 9372081008709192351820) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 7231790286609372577804) (lf 892971) (lf 892971))) (node (node (lf 3154239499) (lf 3506553) (lf 7969930276531855818784) (lf 3154239499)) (node (lf 1080961228892078224) (lf 8855446056262632734764) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728595) (lf 9371972933313251541088) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 6125012664882062114830) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825475609) (lf 98964972421172) (lf 990888681219260464) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 1144039658134208558) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909905947) (lf 1022439171270885398) (lf 52232909905947) (lf 52232909905947)) (node (lf 1024123) (lf 6051252713483388846100) (lf 1024123) (lf 1024123))) (node (node (lf 10551960982613441822734) (lf 1080976069815566412) (lf 1044953874094030918) (lf 10551960982613441822734)) (node (lf 1026932878448541828) (lf 16107044918) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986944728738600517664) (lf 1130525564072607792) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162391) (lf 7010501420816051503126) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335897) (lf 3359067) (lf 1044957169676173338) (lf 335897)) (node (lf 12550774955) (lf 7527082324569524437036) (lf 12550774955) (lf 12550774955)) (node (lf 14027415751) (lf 125359358771296) (lf 14027415751) (lf 14027415751)) (node (lf 1958059) (lf 7674566187574735667212) (lf 1958059) (lf 1958059))) (node (node (lf 11879456911) (lf 3539327) (lf 1044931881579446308) (lf 11879456911)) (node (lf 33538930286643) (lf 1026919677798285358) (lf 33538930286643) (lf 33538930286643)) (node (lf 52232775720983) (lf 1022418279878557708) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 7674566188674247294990) (lf 811059) (lf 811059))) (node (node (lf 6107127819) (lf 1080962875541815348) (lf 936849882932019256) (lf 6107127819)) (node (lf 1423205656064065580) (lf 7896044232040197341236) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 9224371956382669815962) (lf 1022438072027676698) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980484317) (lf 7010555462912068419604) (lf 16980484317) (lf 16980484317))) (node (node (lf 12013854883) (lf 15436144742) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 125352379449398) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101272225) (lf 124809065988156) (lf 15101272225) (lf 15101272225)) (node (lf 3162407) (lf 7969786155846221561878) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3227961) (lf 8191210135125922136086) (lf 286739)) (node (lf 125906229502117) (lf 117656804851798) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262142083443769540) (lf 963872582892437562) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8707908163813707907236) (lf 1022431477910601798) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1138699) (lf 3539301) (lf 8117360113933724549152) (lf 1138699)) (node (lf 130304007577741) (lf 837764096744439852) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770662473870) (lf 139654889193596) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175177933) (lf 999876089398919180) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 94566053412871) (lf 8117360117232259432486) (lf 12013756563)) (node (lf 1098979476296204436) (lf 13690830894) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976533143) (lf 1022399588717477908) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 8191183109130111352846) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832279693) (lf 125353251864630) (lf 127556100014140) (lf 14832279693)) (node (lf 1515697) (lf 8265105214304626065460) (lf 1515697) (lf 1515697)) (node (lf 69825498701911) (lf 127558583844896) (lf 69825498701911) (lf 69825498701911)) (node (lf 139654890127584) (lf 8117540251321749930004) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 1597587) (lf 3547567) (lf 6789122479731647971354) (lf 1597587)) (node (lf 126455112851590) (lf 1035953267547095140) (lf 126455112851590) (lf 126455112851590)) (node (lf 1679437) (lf 117661435084876) (lf 1679437) (lf 1679437)) (node (lf 128108608659625) (lf 1022439175968505948) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9887797105876965343236) (lf 3506545) (lf 7674701306558673305632) (lf 9887797105876965343236)) (node (lf 62125695688745) (lf 8265105209906579554348) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027432081) (lf 1135024762164019286) (lf 14027432081) (lf 14027432081)) (node (lf 1974511) (lf 6124994650483552600078) (lf 1974511) (lf 1974511))) (node (node (lf 83573018345606) (lf 119855827861550) (lf 1044939578295173158) (lf 83573018345606)) (node (lf 11511308765289750265880) (lf 1080981565829988398) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691900407449987383320) (lf 1022401787874983958) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800663) (lf 1044953870335934478) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375858209) (lf 1080966174076698682) (lf 8117540274411494113342) (lf 6375858209)) (node (lf 55530505150531) (lf 12482723894) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843297) (lf 1130525563401519142) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 6125039690877872898070) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171591) (lf 3260753) (lf 7969822186842263846938) (lf 1171591)) (node (lf 12416589993) (lf 139647037456504) (lf 12416589993) (lf 12416589993)) (node (lf 130306960662733) (lf 126458199326806) (lf 130306960662733) (lf 130306960662733)) (node (lf 811083) (lf 6789077436038792790028) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 3391869) (lf 8117540257918819696672) (lf 1140973581)) (node (lf 3557187619) (lf 9298194935630231552044) (lf 3557187619) (lf 3557187619)) (node (lf 6107586627) (lf 1144039658134372452) (lf 6107586627) (lf 6107586627)) (node (lf 16175145169) (lf 7305604285601620901902) (lf 16175145169) (lf 16175145169))) (node (node (lf 10805780631) (lf 12080021511) (lf 7969849220534656024624) (lf 10805780631)) (node (lf 102816351084699) (lf 131949449314350) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357895706) (lf 1130491477735243802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072827) (lf 7674566191972782178324) (lf 2072827) (lf 2072827))) (node (node (lf 15100813465) (lf 14362386518) (lf 8191345275000580702288) (lf 15100813465)) (node (lf 12027664485213765386246) (lf 981902372551442486) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101321437) (lf 1130517868027969592) (lf 15101321437) (lf 15101321437)) (node (lf 3162395) (lf 7010510428015306260502) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1106053) (lf 3490139) (lf 7010501426313609642016) (lf 1106053)) (node (lf 837764100167843978) (lf 8264952087519248678956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040730823) (lf 138553498501216) (lf 16040730823) (lf 16040730823)) (node (lf 2056363) (lf 6789140486433576091660) (lf 2056363) (lf 2056363))) (node (node (lf 14026940557) (lf 94566925844524) (lf 7969822192339821985828) (lf 14026940557)) (node (lf 64325524332597) (lf 102258474139694) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215151126) (lf 1022431474018287628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056437) (lf 1044923084009897998) (lf 2056437) (lf 2056437))) (node (node (lf 14698111123) (lf 1135006070465789959) (lf 127555697344568) (lf 14698111123)) (node (lf 69823216705591) (lf 9297996781644673400884) (lf 69823216705591) (lf 69823216705591)) (node (lf 68725718605901) (lf 1022408385615937568) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544902529086) (lf 8117396136133673811988) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528357404707) (lf 16107233392) (lf 55528357404707) (lf 55528357404707)) (node (lf 4899528773) (lf 1144046255204073526) (lf 4899528773) (lf 4899528773)) (node (lf 843875) (lf 138003608223804) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 828744798835245078) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 8191237156723686408214) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1035947769988956250) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996939) (lf 981886981401952314) (lf 5167996939) (lf 5167996939)) (node (lf 13208400242012121219110) (lf 1022435876628267088) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9597722763) (lf 3457383) (lf 7674674284960909033504) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 8412634126500250615852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395921) (lf 981902374564741206) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676909) (lf 8191291194421656813580) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836929063844724740) (lf 1135001673158066220) (lf 7010591501604692099110) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 1135019264605519918) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1022413882368851988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 999877188910546958) (lf 8389566517) (lf 8389566517))) (node (node (lf 120957017735308) (lf 131950455947318) (lf 990906273405468732) (lf 120957017735308)) (node (lf 4765294659) (lf 8486484157588052852788) (lf 4765294659) (lf 4765294659)) (node (lf 6376087639) (lf 124805576097828) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 5903651740395191353366) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 3260741) (lf 7674566195271317061658) (lf 172037)) (node (lf 3288670247) (lf 125353386246244) (lf 3288670247) (lf 3288670247)) (node (lf 59928820162629) (lf 126457528238156) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461608) (lf 5903597691702104670220) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13758472331) (lf 3473779) (lf 1044939577892519968) (lf 13758472331)) (node (lf 91882494582086001678942224) (lf 9298122878036193493036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101206673) (lf 1026940569861783642) (lf 15101206673) (lf 15101206673)) (node (lf 1974385) (lf 7010438366023221690382) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 131950321729582) (lf 828759092486406192) (lf 1253401)) (node (lf 101716906541208) (lf 1008926169741606958) (lf 101716906541208) (lf 101716906541208)) (node (lf 123159866687640) (lf 1022413882503069718) (lf 123159866687640) (lf 123159866687640)) (node (lf 17114783975) (lf 5903633724897170210836) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228079631) (lf 13690830853) (lf 1044957172092092478) (lf 4228079631)) (node (lf 11953940559313576148996) (lf 1144016568389681206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332690018385) (lf 124806381404208) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 7010483406417541988374) (lf 3162383) (lf 3162383)))) (node (node (node (lf 57349) (lf 3408215) (lf 999883785980313626) (lf 57349)) (node (lf 3154485291) (lf 94561624244268) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 139652339056726) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958125) (lf 8117243009348296425484) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 3506557) (lf 1044956070567182368) (lf 2214731789)) (node (lf 3959840803) (lf 1144008871808794668) (lf 3959840803) (lf 3959840803)) (node (lf 14430134467) (lf 1144046255204139120) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 8191048001141289992206) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393365) (lf 981883683739484212) (lf 7969885249331675054128) (lf 12416393365)) (node (lf 1126002723126591642) (lf 1144052852273938478) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610379350171) (lf 1022418280818081818) (lf 122610379350171) (lf 122610379350171)) (node (lf 2072701) (lf 7010501419716539875348) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 14630469639) (lf 1044957173836922968) (lf 1335331)) (node (lf 12027736550504384708614) (lf 117655797940278) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101321377) (lf 1022439173552586808) (lf 15101321377) (lf 15101321377)) (node (lf 3211553) (lf 8191102048734865047574) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3318163) (lf 8191093047033168429088) (lf 1646727)) (node (lf 26941055082509) (lf 9297969755648862617644) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730767) (lf 15301804132) (lf 16040730767) (lf 16040730767)) (node (lf 7584194661) (lf 8191093036038052151308) (lf 7584194661) (lf 7584194661))) (node (node (lf 1204243) (lf 837764097616855084) (lf 855774093315112996) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 119852807667758) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110882003) (lf 1130525561656688652) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 8191093037137563779086) (lf 2056439) (lf 2056439))) (node (node (lf 120409073868947) (lf 1144013270459334708) (lf 1044939579503132728) (lf 120409073868947)) (node (lf 4228309039) (lf 8265060178308352278580) (lf 4228309039) (lf 4228309039)) (node (lf 15101305051) (lf 137999447195680) (lf 15101305051) (lf 15101305051)) (node (lf 17114783967) (lf 936830091722719252) (lf 17114783967) (lf 17114783967))) (node (node (lf 88253503491431971867082756) (lf 16912523388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 112162668904506) (lf 5973286981) (lf 5973286981)) (node (lf 1859747) (lf 1130517868430622782) (lf 1859747) (lf 1859747)) (node (lf 3522863) (lf 8117396137233185439766) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 972859988790181910) (lf 90119)) (node (lf 125905424130211) (lf 17046757502) (lf 125905424130211) (lf 125905424130211)) (node (lf 15638012103) (lf 126456320278586) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132933) (lf 127558584090686) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1253521) (lf 3490145) (lf 1044926383752790048) (lf 1253521)) (node (lf 90673421184014633310388236) (lf 1144008871808253996) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040648847) (lf 138553901154406) (lf 16040648847) (lf 16040648847)) (node (lf 7315693645) (lf 7674638245168773726220) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570256915) (lf 11543830572) (lf 999889283538452516) (lf 5570256915)) (node (lf 134702591025317) (lf 139646432886830) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 1022408384407977998) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 792711603769704462) (lf 2056403) (lf 2056403))) (node (node (lf 14832378011) (lf 1105974) (lf 8191345261806441168952) (lf 14832378011)) (node (lf 17047216314) (lf 125356405981236) (lf 17047216314) (lf 17047216314)) (node (lf 16980386013) (lf 1130517866417356832) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 7969849205141493235732) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1204359) (lf 3178813) (lf 8117540252421261557782) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 119855828107354) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698520779) (lf 9371954898024021098554) (lf 14698520779) (lf 14698520779)) (node (lf 128108608413863) (lf 1130525566220091472) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476787339) (lf 3457387) (lf 936836688792485920) (lf 11476787339)) (node (lf 26941189316623) (lf 125355869110316) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632368042000) (lf 9371954913417183887446) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7584211047) (lf 5903624714399380570126) (lf 7584211047) (lf 7584211047))) (node (node (lf 12147925139) (lf 8925921326) (lf 855775192826740774) (lf 12147925139)) (node (lf 1515577) (lf 15301640238) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1022431474555158548) (lf 66526963769431) (lf 66526963769431)) (node (lf 138554908639412) (lf 8191210130727875624974) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 4228128795) (lf 139646903238710) (lf 999920069864292412) (lf 4228128795)) (node (lf 14161584323) (lf 9371954894725486215220) (lf 14161584323) (lf 14161584323)) (node (lf 15101321431) (lf 1022413883576811558) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 7305604289999667413014) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3260743) (lf 738675005310926874) (lf 1351813)) (node (lf 11342766245) (lf 1144040758115811430) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 9371927886321861476428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909421) (lf 7010402336126691033100) (lf 909421) (lf 909421))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 7969885240535582031904) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 981879284820557868) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556881) (lf 1135026961187274842) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792527724592) (lf 8191029986742780477454) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 2214797333) (lf 138547525812270) (lf 891809487940714544) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 1135030259721961518) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52233044189211) (lf 1130517865746268182) (lf 52233044189211) (lf 52233044189211)) (node (lf 1693419988264583256) (lf 8191029990041315360788) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6375858199) (lf 981896878013235276) (lf 8191345268403510935620) (lf 6375858199)) (node (lf 918844288368394372) (lf 14630469686) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332555735073) (lf 990888681689284656) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277077) (lf 8191075027137100775446) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204817) (lf 3227993) (lf 1044939577489866778) (lf 204817)) (node (lf 3959775267) (lf 1135001672419229740) (lf 3959775267) (lf 3959775267)) (node (lf 8707854109071898132620) (lf 14630715482) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958115) (lf 720652910220017676) (lf 1958115) (lf 1958115))) (node (node (lf 5436219409) (lf 3441023) (lf 7010555471708161441828) (lf 5436219409)) (node (lf 12550824099) (lf 963869282075574318) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1022407284762116108) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 720654009731645454) (lf 974931) (lf 974931))) (node (node (lf 7969822190145161576596) (lf 1026919680013271092) (lf 8191327243009885143088) (lf 7969822190145161576596)) (node (lf 68723570810925) (lf 1144013269854765108) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029675162) (lf 1130517866014703642) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050138345532) (lf 8191102047635353419796) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11476967587) (lf 15033491552) (lf 11476967587) (lf 11476967587)) (node (lf 15503794375) (lf 1144034160575987766) (lf 15503794375) (lf 15503794375)) (node (lf 15101304993) (lf 124807723647036) (lf 15101304993) (lf 15101304993)) (node (lf 3227941) (lf 7231916392896497319958) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3473719) (lf 7674701301061115166742) (lf 155659)) (node (lf 99517413531813) (lf 1035945571099918422) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564335817) (lf 139650460008506) (lf 14564335817) (lf 14564335817)) (node (lf 128108474179749) (lf 1022438074846249028) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646745) (lf 3424613) (lf 7305703374689027883040) (lf 1646745)) (node (lf 97318390292621) (lf 8043618180232095678508) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074081079438) (lf 139654083887216) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7315497005) (lf 855760899175579660) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 1080958476085460999) (lf 8191327236412815376420) (lf 10403111059)) (node (lf 1098979476296319124) (lf 102262634922030) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976631447) (lf 1022431474152505358) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 8117360104038119899150) (lf 1728691) (lf 1728691))) (node (node (lf 10805747853) (lf 119855827861558) (lf 972881979022753852) (lf 10805747853)) (node (lf 1564849) (lf 138550545711156) (lf 1564849) (lf 1564849)) (node (lf 53332690034775) (lf 1130524463487221792) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072817) (lf 8191237155624174780436) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1335435) (lf 3309885) (lf 1044956069896093718) (lf 1335435)) (node (lf 92370185240710) (lf 1080987064931844192) (lf 92370185240710) (lf 92370185240710)) (node (lf 1663115) (lf 1135009369001230394) (lf 1663115) (lf 1663115)) (node (lf 9076870067985174806694) (lf 1022439175700070488) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 127554086731808) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 138550008840236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432137) (lf 9298194958719975735382) (lf 14027432137) (lf 14027432137)) (node (lf 7449927727) (lf 8191020979543525720078) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832447000599) (lf 117656670355502) (lf 7969849215037097885734) (lf 47832447000599)) (node (lf 66524279119913) (lf 16912449582) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769369) (lf 1022439171136667668) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147479) (lf 8191291195521168441358) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612439) (lf 12483354682) (lf 7969930293024530235454) (lf 6375612439)) (node (lf 8338874188302428700867) (lf 9371981916323250487348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587355) (lf 1022424878693253158) (lf 17114587355) (lf 17114587355)) (node (lf 3326217) (lf 8191048005539336503318) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3490125) (lf 792718200839471130) (lf 188423)) (node (lf 11879653541) (lf 1144046255673950320) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301381) (lf 119861129461846) (lf 121510062301381) (lf 121510062301381)) (node (lf 909411) (lf 5682272791614206427148) (lf 909411) (lf 909411))) (node (node (lf 9961448974183116652550) (lf 3187075) (lf 8117504229121800667168) (lf 9961448974183116652550)) (node (lf 1466419) (lf 9298167914032467279916) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 9371981940512506298464) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856689) (lf 6493947546356924235790) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972959257) (lf 837768495663366196) (lf 999895880608219184) (lf 5972959257)) (node (lf 105015911276715) (lf 1080990361923141678) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033349713947) (lf 1130525562327777302) (lf 50033349713947) (lf 50033349713947)) (node (lf 1040507) (lf 6789122476433113088020) (lf 1040507) (lf 1040507))) (node (node (lf 1318945) (lf 112159246712908) (lf 8117540284307098763344) (lf 1318945)) (node (lf 1026932878649892996) (lf 983094) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 12986944728738600452128) (lf 127558583975984) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211543) (lf 8191093041535610290198) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598041) (lf 3391835) (lf 6493992592248802672672) (lf 598041)) (node (lf 11611234443) (lf 98967589650476) (lf 11611234443) (lf 11611234443)) (node (lf 14966989003) (lf 126458870415456) (lf 14966989003) (lf 14966989003)) (node (lf 1859787) (lf 7969714092754625363980) (lf 1859787) (lf 1859787))) (node (node (lf 14026940559) (lf 112159246352389) (lf 828752495416639524) (lf 14026940559)) (node (lf 31339638579237) (lf 1080962874132037678) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 124803965485068) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 7969714093854136991758) (lf 679987) (lf 679987))) (node (node (lf 6107389979) (lf 1080962875676033076) (lf 972878680487854136) (lf 6107389979)) (node (lf 1564735) (lf 8043618184630142189620) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1130525562596212762) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 8191147083631627206676) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12013887651) (lf 16107044869) (lf 12013887651) (lf 12013887651)) (node (lf 15503909063) (lf 1144039658134208566) (lf 15503909063) (lf 15503909063)) (node (lf 15101206689) (lf 138003205521468) (lf 15101206689) (lf 15101206689)) (node (lf 3211559) (lf 8117360108436166410262) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3277113) (lf 1044939577221431318) (lf 548883)) (node (lf 6641602578041397330052) (lf 1135024762902249558) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 9298122885732774887482) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 1022435875957178438) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1006739467) (lf 3359079) (lf 8191147090228696973344) (lf 1006739467)) (node (lf 130303739076749) (lf 9371783753541599313964) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 8265123247394833252438) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 8191210129628363997196) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 94567060668460) (lf 8191147093527231856678) (lf 14161240211)) (node (lf 31339772796967) (lf 981896874993221678) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068439) (lf 1022405086275698708) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131109) (lf 855761998687207438) (lf 8121131109) (lf 8121131109))) (node (node (lf 87971266199692) (lf 126452763508790) (lf 127556502716476) (lf 87971266199692)) (node (lf 1515681) (lf 9298122882434240004148) (lf 1515681) (lf 1515681)) (node (lf 6510338135) (lf 1022408385884373028) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 8191327227616722354196) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3178821) (lf 720660606801412122) (lf 1597603)) (node (lf 126455045701766) (lf 1035953265466703879) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388921925) (lf 119860458373196) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388489) (lf 1130525567025397852) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 7969849211738563002400) (lf 81000834017446539126980612)) (node (lf 62125695688721) (lf 8486466138791496826924) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101206729) (lf 8412724223781565628506) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 6493929531958414721038) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 123154228576302) (lf 8191327237512327004198) (lf 963853893275631750)) (node (lf 11511308765289616048152) (lf 117655797940270) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509721) (lf 1022405086409916438) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800631) (lf 8191345238716696985614) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127759) (lf 102263507845178) (lf 8191327250706466537534) (lf 1812127759)) (node (lf 55530505183301) (lf 1026922976333217846) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690051161) (lf 127558583894054) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260685) (lf 6493974572352735019030) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3342673) (lf 8191183115727181119514) (lf 1237127)) (node (lf 15637815465) (lf 1144052852743716988) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301325) (lf 131955757547606) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 7010438364923710062604) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 3416479) (lf 8191327234213792120864) (lf 2214731791)) (node (lf 3959873587) (lf 9371981911925203976236) (lf 3959873587) (lf 3959873587)) (node (lf 6107586579) (lf 9372081021903331885156) (lf 6107586579) (lf 6107586579)) (node (lf 16175145137) (lf 7674539167076483022862) (lf 16175145137) (lf 16175145137))) (node (node (lf 12416393367) (lf 12080701492) (lf 8117423173124600873008) (lf 12416393367)) (node (lf 1126004372998078634) (lf 1144046255204073518) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584816600607743361050) (lf 1022407285701640218) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089211) (lf 7969714097152671875092) (lf 2089211) (lf 2089211))) (node (node (lf 1319057) (lf 14362402902) (lf 1044956073788407888) (lf 1319057)) (node (lf 12027736542807803314182) (lf 1008923970718318646) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123710025179345) (lf 1022435875017654328) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440927) (lf 7305658333195195957270) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1187975) (lf 3539291) (lf 7231862355198526914592) (lf 1187975)) (node (lf 1417261) (lf 8412526040109193527340) (lf 1417261) (lf 1417261)) (node (lf 14027382927) (lf 139653010145376) (lf 14027382927) (lf 14027382927)) (node (lf 1663147) (lf 7010501415318493364236) (lf 1663147) (lf 1663147))) (node (node (lf 14027071633) (lf 810742499852582956) (lf 8117396144929766834212) (lf 14027071633)) (node (lf 31339638464533) (lf 112155286749230) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 1022435872064864268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007267) (lf 6493992582353198022670) (lf 2007267) (lf 2007267))) (node (node (lf 12550627467) (lf 1144013269854748677) (lf 7674701319752812838968) (lf 12550627467)) (node (lf 4228341807) (lf 9371783757939645825076) (lf 4228341807) (lf 4228341807)) (node (lf 68725987057741) (lf 1022413883174158368) (lf 68725987057741) (lf 68725987057741)) (node (lf 14093884496544902398014) (lf 8191183112428646236180) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 55528357437477) (lf 1089656) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416071) (lf 138546787582006) (lf 5436416071) (lf 5436416071)) (node (lf 1876195) (lf 15571116092) (lf 1876195) (lf 1876195)) (node (lf 3522861) (lf 7010591492808599076886) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 8191246163922941165590) (lf 1204357)) (node (lf 8412526040113757855876) (lf 1035947770123173978) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107521091) (lf 9298140900131284402234) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563297027211302) (lf 1130522267685158992) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3539303) (lf 7969822190140798730272) (lf 10403029131)) (node (lf 1062946280693907596) (lf 8855355984270085161004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418129) (lf 9371927891819419615318) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484301) (lf 8117540246923703418892) (lf 16980484301) (lf 16980484301))) (node (node (lf 1243006692703223812) (lf 1144008872278605868) (lf 7674674288259443916838) (lf 1243006692703223812)) (node (lf 34638307581975) (lf 1144026463994478638) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 1022418280415428628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 7231979438893234110478) (lf 7852564533) (lf 7852564533))) (node (node (lf 120956615032972) (lf 8926462006) (lf 999913472794427452) (lf 120956615032972)) (node (lf 5033730115) (lf 8855419039062914973748) (lf 5033730115) (lf 5033730115)) (node (lf 8523604059) (lf 1022424878559035428) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 6493947550754970746902) (lf 3514795) (lf 3514795)))) (node (node (node (lf 303109) (lf 3342661) (lf 7969714100451206758426) (lf 303109)) (node (lf 3825541159) (lf 1144039658604183652) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 131955086458956) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 6051171644292049518604) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552835723) (lf 3506547) (lf 7674728328156437577760) (lf 112711552835723)) (node (lf 11216124826914795094032) (lf 9371909854331165917228) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16174948497) (lf 9371972930014716657754) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792662171728) (lf 7305586271203111387150) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1677910037) (lf 131950455947310) (lf 8191183127821809025072) (lf 1677910037)) (node (lf 1531963) (lf 1080983764853276718) (lf 1531963) (lf 1531963)) (node (lf 119311374549144) (lf 124804636573718) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783959) (lf 6789077440436839301140) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375563279) (lf 13691297868) (lf 7674737355146901635140) (lf 6375563279)) (node (lf 11953940561512800755716) (lf 13690830902) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 53332690018337) (lf 96765278126128) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 7305631311597431685142) (lf 3211535) (lf 3211535)))) (node (node (node (lf 139271) (lf 3424599) (lf 7674701303260138422298) (lf 139271)) (node (lf 3959791659) (lf 837764092583591980) (lf 3959791659) (lf 3959791659)) (node (lf 130306960629901) (lf 123159932829786) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941731) (lf 8191029985643268849676) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 3539325) (lf 1044957170078826528) (lf 3288473613)) (node (lf 3959840787) (lf 9372080991117006307372) (lf 3959840787) (lf 3959840787)) (node (lf 14430134419) (lf 1144052852273938552) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 1044919785474965518) (lf 974965) (lf 974965))) (node (node (lf 14563877013) (lf 981883680853491719) (lf 7969930285327948841008) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 837768490630168628) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 124804905009178) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 7674584206371291693076) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2617548835) (lf 14630838362) (lf 1044957174105358428) (lf 2617548835)) (node (lf 13490512067) (lf 1135024762163740726) (lf 13490512067) (lf 13490512067)) (node (lf 123709890961617) (lf 1130525564609478712) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244321) (lf 1044926383081701398) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3375457) (lf 6494001599448057430048) (lf 1187973)) (node (lf 33538393350157) (lf 9371756731943835041836) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966939847) (lf 138553766936676) (lf 14966939847) (lf 14966939847)) (node (lf 8389533805) (lf 7010510422517748121612) (lf 8389533805) (lf 8389533805))) (node (node (lf 1543675923) (lf 918828887084204039) (lf 882795691481989156) (lf 1543675923)) (node (lf 101716973740197) (lf 123151745204270) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 127558583681036) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 747675607495917582) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868939) (lf 102263507337270) (lf 7969930289725995352120) (lf 120409073868939)) (node (lf 69823216672815) (lf 9298077846437966217268) (lf 69823216672815) (lf 69823216672815)) (node (lf 139103053766861) (lf 1022421579755667488) (lf 139103053766861) (lf 139103053766861)) (node (lf 17114783935) (lf 972858889278554132) (lf 17114783935) (lf 17114783935))) (node (node (lf 88255274378863047984037892) (lf 16912539772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973352521) (lf 117660227125306) (lf 5973352521) (lf 5973352521)) (node (lf 1876069) (lf 1022435875420307518) (lf 1876069) (lf 1876069)) (node (lf 3211569) (lf 8191183113528157863958) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p37588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186a3d4c8c10f5201ca980c4ad260201ca995c88f11922362994c15701251f3646787cc9173235c45c86f08f571eac0394c4990ca1f0e46887c28f6715d462445138f66144c1604a9186c62a42993ca7f06c62a5a992d30d0f4d219e43388c126471f7c0e8531f8ae64c7a990c5750ae6272298fc57518714c766348c750ae2310a98dc15902694c6640a8800a62f23244065315919222ee45d86f0a627230443347bd919e1ef2988c7330d5a1244247858d07a21dec94b861aa61f2274410530d91a21eca985c31d24d54c2602a805b091d4c1e1b2836311ed4c1607b80929933164464c47ab8f56047c45487c6a4d301cc9348868a6034c043d4530390ce4c0646088528fcf23043f34a41947e290404952ff81de024a97ec2cb0592024a97dc24103f94be63ac86bb085a1e1c3808564a5d71d642b485670cd64baa97bd2dd0ad619e427184e104de4bd61358038a5e70ba4173929aa5b71d4416b816f2422154c412c825106a21da90fc75306ea221a436c5cf243e21b2945c73b25b5217e464885e9143196c35f928b11414bc607c8092a5df20d44125275901e2276459889c91c31d4c1ba927490371d4c16b837306891dd6470881b0e9e1dd43748344a5db489446952eb8e021e1a8f4c36f23d14ba620d92e4a5cf133c2c78550a5cb1d4c0b785930aa94b8e9498678a5c305ec8f952df8e661ab43b952dd8cde1c2c2b552db82620c9294ac86f25294b66259848ea5af108c23052d5881a024a969c75b23c20d748f182e705d24a7a3eac8cf0fa94b469348072a3c31d6c33b827104e64782967c7df102b230440a481990fa2062966c4cf09e94b2e3138640a5931aa43d152c78d521dca453c8a70cb54b1634b842d25694a763ad870f05ce0ba494e856c91ab1d6c2b3870f06bd1e763ce88d4a50b1d4420d868b25091e8e3a8886f0f464a52960c6a325814b0e13692c1818a0a7a3d1c86d0ee61e8c36f88d30ec14afe471886ca52b1d442aa85530ca24a5290dc75b02fe10cc90d92bc8ef31d3c3bc52bd8eb609cc0bf835ca5771ad492648878e6e1dda437c74d11c223943d1879d11a621bc95d479f8f3e221a95dc5550aa6192c3718760a573043c09d453d8d5248b229cc2b10735148629c808f0a79146e29087010a354ade358874f0e6e0dfc3ba52b58d6a19e2959c42f085600e2958c74f0ec21ff4957c74f0e661ab43ba461f8bea187a956c5f90d720fbc3a0862ea557108c94452a9849a091c30942318bf217f411852a7a3d61dca8f2c65b11a6238c450487590ea479491652a58f3e21d2951c75b0edd4a8646b886ea53f10cc94ec43100714a6e21484250071487690e886e875b02b41d6811700714a66350829aa52f226c47352958dce1dca949c5fb0bfa00e2426c8b310994a46360928f91aa235c456528da3ce22aa3fcc68324f61b043fc928b91c622aa944c6a324994a1e20d874f250b23943ce886f11c21e8c46985750ec21b8c2a852838d524a063a78774a4ff07b411b527d8bee1a7492647fda4de23823d0c7a10ff9226e464889aa4f7097415982ac86af19b433483569147228c32d5279858e0a6a93bc0c5054149d616b8344a4e7098c16b834c8ee71d3c3b9527190da49be47188d28ff722cc3fd526d821204aa935c33500e6205c934c8a90f550c56023824703ca086a185c30b0df60c52933c7c311a21f72932c4db0acd498e1708356a4c31c0c3878518a18f13f42818710a18b431486383f7219943161fc83ff2189497e022815d012549760f28219042e496e392830ea4b3079410c5257861e0c2c39282530c81495612482470535494e34d86950c7d49461a981eb04e911fe23f924f07e211cc1d18460a49f10042018460a49b1d6c1368678a4971ae4924c4230cf1491e02c824b012549161228330a48706247a852418ac619e2289c8d10ffd1436289850d0e2148fe36a84caa47b016c2038092a47717e43ab873d0e2148e60c18312a46f063c189523588221b5432147e591a21f92918c247246148ce1c58393228548c602c81e5046500060098007000201cc1ea87a51083233c42044c18982024a917c74d1036208c3d1879f11a621d42a985550dc6192c3b4522d8e9e1cdc1c0877aa457104404952299176232440f52078eb216949035227810e14ea912c8e31035488e3a782d70e6e0d349018774a443483c2e5521f91c621fa90ec79d11c9486e387856c8c7b18f42b651f38eb647ca90cc6a1053d47ee2f9871f0d1247ea90bc2e1062518462fb8610a42b1d64213856aa4271d5434f84270ede1be42b5521182de0d32907d1e710fd483609881caa4170f0c01c52098eb2136c2d59207885a1592902c75909b616ac216856ca3ff1c7434683670ec520763a7920486931d3c8ff87a311a60d2440e879d11ca48163bb87790dbe191c3b14349868e1b941a4520391ca480646b881ca3ff1d3c40d88e1068e1ba43bb51fd85a60d128fdc1fb0c090d261a4864d0ec547e63ad8356a3ef103432151f58e9e21b443787a30f3a234c47287610c8e1dca8f9c26d06b547c60b782630aa61bbc1a651ef8e9e1ddc472879d10de106c34791ed0dd615428f6c74f0d6209743ba91eb8cb62394451c8d7114547a63a8816f0691479e47188e0a3cb1e7c47551e38ad61c3c1ae51e18ad618f627084e3007118ee31d80910c79) (ReplayFast.packedGroup 6 0x4d29f0c7c30f494f7e10a93dd8d3a185a90dd21b253a0d629edc0870a854f661c293c0a7af109c9dc53d582f64f3a9e9c6a10edd4f4613691f8a79f109c2c0856aa79b0b8438853cba54a23ac3bb53c98e561c549db53c791ca1e743b053c58d0a1c6c3b053c38d3e16243b753c184da498a9dfc20905354ef61f7848aa7770e9c1e353b98d46031423353b7a3ea154432586510ec21ff43b953b5a3ce1544328877289e70f4427953aba5524eac11753b38a4a1d1a9d8c7fd0ec54ebe0bd92d2a75b05ec2b553ab83ca184a9b5d36b11b94ea63b192ed068d1bc643086f0a74f093411753a591ba1d829d1d2a10aa14e861dc883f00e54e7e8f1848ea73b1d1c9cdc85b11854e66193830ca72f4a943785395814a03429c9c79d11894e46087938f82ae04d29c6c7170e914e2e136835ca71309643215387900a1e9a9c2d0d9205606b48dc53838f4e201415f5381842a0c329bfc83907714df6258842309154dee2b8841b11614de62b89356a6ef15dc9bac68b0ec14dce38a93718d1615d49af936fa4e21d829b5c79f0b954d7e267857526af106c2a8533d84ae18fa162c2c50586024a999c10f02694cb620d8554a6231e9c40282c0a5f71a2c2bb92b0a5ef146c28c84df02694b9e2d184db0ac94b6e2938746a50f098c1a6527b8bee184430a86f50e4a093c33c828d042d49de12b8642891b19ac246527387460fc292ec8a31131490e3cb879aa4471d3c988521180764cca8fec75925ed47c61bb91f0a3c701549b548e38bee4d5a46bc37325b51fe615987f88c7b1d6431e48d1808e4972467c67f250d11fe02d847e91931d6c8f148c78ea64842460c375244522fe2fa935e917b1d4c8fe48b78bea4cb2459c697267922c63a892e6915300fc97d48a78d5649ea452c6a324ed225e1b89272910f1d3c443488d830a490a300c5f30c01186e2fa861a83ff00fc0ff4201807e08020fec03f03f90eee02083ba877301041dc43bd80820ef205bc03b016d02ce01d80b2816b00ec05a40b9807602e2099c04f0265048601e8120819f0134067422980a208a2115c0510455089e0288226824700f409143bf80820efa101c03f040508b6028822c823f00f408f43d780a60f5a1ecc05307b10f5602983d487bb014c1ee43db80a60f6a3bbc74f0eed18762fa861c9113235c44647ad91c61eb242dc8e3112d2156471885a907b22a441e47e991521fa23dbc8a90f6d200e4548802908f22a442a48459152211a00dc8c1003520ee460883a8fe323043f847c591821f1241ac8c11089204641a88108fef20d43fb47db906a1f6a430c88910c1213e444884e8fb322243ec488f9166229a43ec8b3116121e646488c6900f232440348339192223a26cc83309b120fe419883e90d720cc43548579066215a424c833109120be43e882e900b21f440247eb90fa1faa3ccc8d10f31216646888789073234441c482991a220a23cbc8cf0f2d1fb646787ec8de322fc37847af917a1bc23d6c8b70de1196e452865a89b3216426c40738f5e01ca3d3c7ad00e51e963d380728f371e94039401b8f36006a3ccc79900354db60f98604868b1d4c1a2434d8ea60d321a3c753068d0d2e3a9834a8ec31d343b047698e9a1da23b3c74d0ecd1dee3a7877a8aab1d442aa45598ea215622a8c7510aa1154e3a885528aaf1d442ab46038be6180a302c5f30c094d4e2fd9352a637015c98d53318bf24cc29a8c4b326a14b0e35192c2a5f316bc97c527f80b249fa954c5f7255149b6022926ca53309b494c52b980ae4ae2932c75924c9498e3ad9262a4b3091c92c52518156494291ac259246908be02c822e84670164119423780b208da1f8c05b07e11e1e3ab8786846b016411a4219808e08622b4c7590ad1159e3ac856686bf1d6c1af456d8eb215b22b2c7590ac915ae3ac856aa42715fc90941f18bfa07c21d7c5fb075d18be2fc862e826f015c09b413b80ae04ea09cc0570271034602a80d0818f010c063412b808a04aa09ac0570269184e2fb86128c5b17e4316462b8bf218aa314c5f90c51085e0238216843f011c10f421b808e086a10ec04704390f2602483c8878f01241e343cd80920f321e5c04907950f3e02483ce86b31d6c1ac435b8eb60d6a1aec75b06b947fe3a691fe8c2b17dc30a46178bee185a3b7c7550edd00a60238028a5bb1d6496e423180b208c23cbc79700354dae06880a7015219e208ec073023a1f0c3d353698ce209cc138871126cf137426f8038a6cb19c433780af25254d8e889913d063a3f8a9b0c1a10336027c063535f8d5a18729aec68903f60a129adc5990b3e32e29acc05b0a354d5e2fe867104360a729aac6b10d5a2d429a9c40508160eba9a8c6b5269f108c248402980f600a410d534da0823f140db8ef0a697479c44553478bea1abc39c9346a6931c6c131934586f24d129a3c2250c394d1635887758e9a1dd29a1c71b0d0a1d8e3a68762901b04c4464880d06451fd645987f4a4df01140238d211b3a0bdc6e847658e9a1d928fec26323f91dd63b1926f0ee94d062cd8772a67f1d4c131837106894cf616382a2a6770114023921691230bec404c891116620223f9c88f11921fca99cc7fb104122ee46484cd117548a691486f0a66f07ec6ce5335847636da992d32500e54cce039932501714cc6359862aa65f22cc448532d8d5a)) (q (ReplayFast.packedGroup 6 0xfe485983a307fe42d485e808d07e649cca5d83c68a231444a60c113027552e617b94b8a97f1f0c08f54b980de01c410094bd02450f7603883f302b205940af8fbd21363d4c1ee94b9216a0fdc1fd90b3216242f493983eb0c4e1864841831d079617fc307907505ee077c100822b0fda1f8aa5ec7eb0f9152e62f483dd0a411efe98687be9b033d4c037806b086a114c7348097023e51b405a43dd810e14dca5c81591f7a057c7a980ff02ca426c04694bd2162360485a83dd2179494e0e28ee887bb12cc273806f00e20fcca5d86430c8a42cc30c85ff0c1e41d417b81210f821f1c42087e907ba00641004d81884652f485881591f7a01e4040808d07e635fc6c083f7216642f427f85070a020e8c1f790bb2962494c32187110d6a4d4433c80a703de00e408a81bb207152f604683f307ea0fec85e90b3216a52ee1f784b30c8552e61f990bd297248fc85a54b987e60fdc1fd90b307d20f1c85840cf812e033aa5bd0bb0bbe113c85883f5216611dc77494b702b252caa5bcee921760fcc29d94b58a1252ce0e28fbca963182c1e554afa50252b69018344a957093c10d5291a5221d82a54d2b328e5529e1288218a85715cc2c8942aa94b077c100822b0bfe186432052d580924b52a51d2d100e61f444248133002e0f52980c3ff0b92039498054a18c1e0f3aa4fc09d018d527621185852771526e637857318c5526626d851ca92f21e43a453c98b364f22a4ac4cf18d1524e8d2919b0b8242a265bc5950b3632daa48c64725011ba637483449bd737d42de8deaa91f036406b90908957039406d8ee2894b129403584aaa91b0ffc714548b899e31aaa44d09522ca17248b0548799261c645c854858e664abc94b88b6a9071c0c387851ca903046401c5273880249caa3fc87911cd51f60ef81fca8f70a4c10c4cab9a660be46d24ca18ed61c841e58460993332ac64c8ca0a8731c6c9584acd959a15f42c194390f29490e1119242a8f31bec1ae547782aa04e2566cacd18c951d615880b1053d51ce35c8678a8e306dc77454398f1216bca1c546f8e2a1d92a36c7b70f8d51ae1d584e4a8d31cac3bb546798ae149c6455465a6d247e2a31c10f026d516e37386510aa1500e1688322a5d323ac46e87790eee191c36f876099bb1caca024acda8062b3466e85d525d1513e43b92a525de23aca2752e98ade1624a2d8c09187e4ba46385461a8aa2f3266ed45b0ade2f3466e876d191e16241c0945511ce4c5ca3086ef13e227d461f8c8b083615540b48b2b23de2aac9c591f30e1a0b8417482e707220e345c592b3065249341918489036e068c77254618aa2106c61f545ba54a23aca2d8bcca8bf07cc301545d8d721d041f78628a8b75154647545988261912a2bc1fb0e3e180aa2ac381110d2b362a28acca8a7239490088c6a8a30e0c3bb544f86f61de43bb86530dd20d32a25c383289551361b188bca8971ac43bc54038a8a1e24a0154498e5a4c52a23c37704c6231aa22c37704c621dc97788c6a887068c966544182de0d2a54fc68b153d2b4e342868d15a550fe10a8312a87b0b849b49262959b2b346465437a43a1552a10d2b30cf12b365668c64a7031c949c054058ec21ff43bb53ff808e011418553f1a6d20d72566cbcd159a0e0439b87710eee4a1461f85850f294ef63a08710996312c42118c298d724ef256cc7250c212b366478bcd18522b343c6856f27ee2dcca088c71181205bca1093a906c62e2a566cbcd28060e1465894370f1a15bca098ad90e2a1aec3c3870323f20d641368169159a4ffc2a94cb1a8060e149f84c298ade2f346588c29286e1d34a0893ff280a3022614ccb128062f3439f8c28a877027401c4c298f1a15bc2c5878d18e24fbca08838f18521d844699225257e508c6044c298cf61a14346942118522a4ca05c0c5042a0a8a658d4030f1a0e14170926306b219b43c386f30e521cfca1d4acd90e24a9442f88dd159a2d56346876095b332c45aa813106fa4052566cab9159a502c56c543b82d215bca0893ff1916062c2a98c71061e21c462b832710f2149c3a554038baa500a5a7c6b1169d337639b873119b950e62d4940296e70b5c5b954378e761cc465851f5a3ea4a52a1ac2e106b921d60b788d70aa6194c43a5433842a184aa01d4030f2950c68f9838f25852a7e3468a9ea85f4a5c9a352758e7208949a39275064150b61708358a85721bc3bb54298cb21552a13c1310a4e13d2a12c27306b5508e1b982d702de0d3432c92e4a843192c326837305ae05bc1a6882525c9500e2b79402a83f04c480854038f0a500c632541790f21d2aa01cbcd282e500c595540582de0b5ca025417a82e2caaa0ec1a3034e4042a0dc6490ec1506641587c50241505e2d88521191631c46048bcd28260df462b94158262149c808541382764ae40888358a8231c5464541ed87360924117827103da47e2a07c7ad11a55036048808d0a85502e098852725991bc637884f4a8131c549bb4b7385a22dcaa03c1312599501646b85530cae4e5aa01c26311ae16c49ff54018cee0a7a9ffc4cf18ad4ff6098873b25994fee9178346a7f3056409c53f786fa0dcc58653f5849608d2971c17f02fa0d4c97153f3a4e215529f8c73f27df1aec3c353ed810e132a9f5c2e1061d4fa62168564a7cf0e3c3c353e5a05206ac79953e382aa) (q (ReplayFast.packedGroup 6 0xf4424b848aaa8f055c09c554590b6234aaa1c8db2a8321f435f553f810e04d294ec56d08664a72a9ec3ef0e8214629a0c735268154ee2b092d2a6471ea499155398d3a0a7aa9bc2f10c05492e2fc924aaa6b0ec43005533a5de23b494055318b464992a97d5070c0554b606f82bb01664c343ff552baa0e1d1aa94c749112721e4457484f8c0211144278892aa4f094c10f5525881a0f3aa91c3b108895486354951f8d02547624d86beaa37097c1a2551985621b02a8bc1e5045d53c6354872b29e24a02a8ac4b125ad544e1d88468a41b0e04906539991d2239c99788790c061d240f99398aa231c0c186550fa9f623a2a86c2150d3a0a6aa85c8891159525ea4b88e6aa13180c3a4950791122312a82c6bf0b861d1aa2fd32f28bd540e8f39280aa030b94093830ea9ff04a416254fd85460a7c104826f007153ee43e86c0a9f3479c3b954f78e3a0d8c3b154f5a51a1dca9b6c3b126d953ce26d93cea8671a74a19543d8eb650f2a78d28d0d7d20469a38225113e204419254ef954a2a8c2b98aaea9db492c1f854eb8226044438854e981b602d43da883507a9539e01993e2a9cb03fc090446b88d6198c23154e388be113433c54dd85ce09c41ae54cd82420cc4924c8190f911eb61fa839d023e53341dc450787960f1c34d9248887b188c28383f0820b037401d804f01fe1eaa081c6650cee119a00bc5c900e201b403494e103a21f743ef87c3107253749898123023e10f429a8719002e0414081872f0f5a0ef44458602a9c301c4036806910cf219c29854df860a04aaa6ec07100da1f0c41c811f002e0ee2424c7250c2d1f4e42487d289270e741dc448d891a124a80fc053009e407a402c6b70f0d0af63d388050579536e1dc883f0f7553660468540a9af03e426554d588ae132aa69c58127ad4d3e35d934ea9a319743358466a99f2ab42938aa0a99b20fc3e552918cfe4a42a63c6630cee0a6aa5dc339073552de350949f8e461dba3dfc44b08b219e2310c153021204d21eec243007e013c0a192d08453052c07f84ef026501961f98065211a08a407c90b507ee0fec85990b107460f1c3df90b707ba527c2e98620a93f0fcc032908d045203e485a83fb216242f41fb90b30746527c07994b58846119aa4fc60707950f76032908d045203e485a83f721661efc85b83dd07e61884280853a8c4342ec032908d045203e485a83fb216203b477490bd07ee42cc3df90b70846124431094b524e508a6032908d0f7e42dc1ee822921620fd41fd90bd216642d412b86d9247a010ca4f847308da52dc23486a30599527e11490b1217a019484683fb216a1b643df90b707e6494e2f484ca8453019484683dd009208a485a83f7216642f412b923c80cb0fcc3df90b700ca42cc1fb90b507ba0772032c0651cd21efc85b949f0a02142485d8fbd297603a492954bb87ba019473490bd00860ac491e82590735527e3df90b707ba0fcc29f4d8181d2527a032d0bd00ca41d402387bf216e0f741f982531b0242c4a5094c500560e8ca5d80929b03019483a8253008e0f741fa83fb216642d491e80ef1dd20fd485987bf216e0f741f98d810a7d531630783caa97b045438854b381fe047a6c0c7bf216e140428494b321751fae0f4821a8a73183410d41ff8c1e1912032d0bd04fa01940ff8f530fd6096429c47eb808a0f741f9923d012642cc02c83f5210642c40ef8d8083ff09f4a3681fe8f7301bc035807103fa1fac3e487b92973048400780b29b0301ac03883f300aa00ac77483cb012e17fca6341ff823642f4032827d07ba0fcca5c81ff21660fdc1fa90b521624b5402b805500563ef477483c701fe3602a36c06f00d6004400a946c83ff019485e83dd00b609f4a5c92d521620fcc049801f0f7e42dc03781ff0f8e047c07f8fbd0a1204da0ffc06b00e21edc3f480b9076e07faa5cc06f00e2093412c90832136077c17b8123076752f40fe42298f7e42dc1ee83f303bb17a42a14065a17a52e485883fb216a03bc774809704fa01aca628089297242c41fd90b501de3ba4032801507ea42cc13e807107e607fc2ff83b703ba186431382292105077604484bf0c7d019604b83f5216609f4035807101661ed43d887e700ca07740ff406587ea42cc032806307661e5c0eec1dd03be420ca65c627046552e613e806b00e20fcca5c8011012e3ba407790b507ee42cc1d183cb078e17fc21a81ff0fce1ed405c54b9a9721efc85b83dd07e60f2c1e783a3297742cc1fb90b5098e150aa5cc08904fa01ac03883f30bfe52ec21a80b70f6a1eec3f3885703fe077c84194b90b6a131c85a83f7094a42cc35e86270c8552ee1f983c7074642cca5d83f71dd203bc85a54c98fd61ee2a63c1ff298b1f9ca61c7b5016552ee15880b1019203ec25e94b98f7e42dc1ee83f30a8551b6059946d023d1fbe080811e8f7f0fe4859805b07fa42c41ff90b5217a0f7403584771dd21fbc21a8453096a39a496a8097049a094c12b908320ea4234153827d019e1efc05b47ef87f242cc1fe90b107e60e8c1e3422980d601c41538097045202dc98687ee87bb0fcc1ee90b707f20ff485990b107460f2c1ee90b707fe42d41fc90b308e611dc85d8ee929660f7485b83f9216642f4a5d862721060ff4858860f20ea077c2ff815702a6426ca5c8f52a9770f7485b83fd2162) (ReplayFast.packedGroup 6 0x593e0a580fd023e1f0c3ee806903a217248a4847b2c9b3c1cb25c1ab034a3f8c087904eac930f1c8a25647874610041e35645881614eab20c1912c824532b21c0e1087e02d2b20c18f03063a0c82780e1088258fe04c80b4ac7b1cfc2d893eeac770fdc1ea563984b2024ab1bd14908ee3c1ab1ac43b0f5958ce2429146ac63068c09c8fe2ac5f11ec783562d8fba0742b15c109026d58a6129923cac4f11dc8a35625849a4542b11c0130169588600f80270125587e00e802501250bfe18382ff0e2158761fb84a6a9734c34a5c561b82920bcc9229249a492048ab0cc053073a4e8291fc4110bca48fab0bc2ff0435585612c8640ac271ae431540a3828e1fba050c0a1014619e2b08c03d03a21f743ef87c30f52002408f54c5881a5312abdc2472af5583e0448091018e00c41e347ab807a1eaab06c03d02960ffc3d540b7812e10fc05b40f1808603c4049560b88e211f433c5253881e494ab04c3f5073a0f541dc883910854c7e38a8762a63b4c7c98e8c5f0aee30da98fd31f2639120624084870cf1112e07a844b0146031ab03c10105ee04820ffc40d03fd581630683148f4f1e9c40c8330ac07023404883cb006a04aab00c03700660f2c047812a9893052c08f8c490a6157fe087931aa44f022c91355fd885a15aaafdc02f01a157e611d81df040157de12c82510c25001642292d1000a0f52915c0f9245557d602083fd25a157ce3918721043557c62778d50abdf180c4448898abdb33d42e48cf69bff37fc2e48dfaabd738cc2df8e3aabd3029494955e79ad217246b24d738ce235caaf2cd191b36374417c8d1eabc7035c68755c387e6573caec4d738542574c14f4d579a2e052c6c440298d421bdc3b786710bee17e40148d571ae60654af14d738052355c6bd86a10dee1dbc68b95e52b860bac17c82f31ae6566c6bc55e58bee19c42fc818d2bc70a7c6958d94abb710fc07080b8ab8700a46ab8d170bee1a8437b876f0b1217ec1e68d830ce217e46a981011b2a18ec36a8d2b1b0a0a6c6bb83fb24aa094c0738d750c82014411e84131b12052cae14d578d421bdc3b7867103260e6414f482d85e6052409040298d4219c46ab82a10052574c3ae86f70ede093caed8305031617e42fb8d2b04ee20b46b855db8e1a1bdc1ca830e9aaf17e42fb86a10dee00a4695876f0eba06340ca82932bc617e42fe8277072a0b0c1c78233266a37840a38d192bce57946ce95db1aad579e6d58d592bb70404aed55e5a8fa1f943f3881310560cc41b683191bc5578e2fc85f71a5634caaecce1307f638a299ad3351b49571617c947c9a571b5c31d40298bee1a8437b876f0b1217ec1e685870ce257742fc82770eba0a7c14d818d017606540148d158f1e18ea09ec14f028e34aa014c0291bee04f46f08d3304a2571209ec13d029e05040a38d2b1a2a150c290958b081e1414ae055c58bee17f410d82eb2b8a576408080ff1a69571602b929301fa576292ac6710bf217f492a823280531c342fb85fd0dee0c9c187821b00520c54048808d04724a4c2a180fd2b8a37daaf0c7c7023d57160a695c51b9e384c6998db71c66038c179812100a20ff49f055df81d2027406855dd808e010c15055db828e3464aecd41906d920b66fb870d0bee17f437b82eb061a0db4a3d882d19fe1edcaebc0dd2bab026405955d38bee17f4a5555d182be150a68cd5d11a420bc468c55d185e60bdc6ce4d1b9b560bcc68d55cf8bca53526f6cde90b9237b2ae4d5c90f49573606e80e519e9572e3d487a50f6a52e63e194b8ab931f0c09155c788ba0f32ae2c03d00823492ae1c03d02395706333866f091556fe182959aab7b38a42e48e329a0f01440268d069127224c36055bb9b9e08f46db55b980a236daad1c4052b4556deadb8d891b2216f46c255b7ab6e38742df8e24ab6f17242e08e2eab6b34ac2e48d26ab6705942028542a9e319f4a78559b8bee17f4acd55b1907a1f42ad7c0e3262156b637f870b0a3e11cc28e559fab5a3634acf8d88ab5b56b42e485c71c5556b671085c51c3956ae2fb85fd04a6086aad4c58f2b4f133c2a955a58bee17ec1e548e380fe022407a80f911c5568e2fc85fb0a020fc2ad0c44f08120f22acfc5c31b09567620480f508a6132aa6ac0f529a94e1e9c382baab37094410d55999af235cc17b8d16ab2f1c843b7559582f205d401c55938d521cac94054338e4a50ca965c407259549a69348530ab232114434558f862a55ecac6c69d0c21562e0ac85092b13101429f52cb849a4b2aac3c3a30795561641e8868ab0710b424855818f860482abfd4eb027555f61258232a4db054c936557b83ca085aabcc2ab22252bb638e871b15d955de173827123f14e9e31793a70c5155d630b82530c2155ce34d83c30c2d55c635182a082ff05fca1251078e2e180274ace95220e09f48a7556f8db60e6aab6c17b0b024b4aab5c0eb27294a76387929caad319dc13882730c79559e2678558a82f505c47355658e6e4a02ab1c423096630a2a7cd4f9118555862138564aabf094410f555d8e8250f2aadc03304354ede39a84cf276d55669d88772a76f15cc9db555783863b9aaaac155026d554e387855b0ac247841af5271a4e2155aaa8c72f0ae6149c9c9c76127261d1aaa7c3ef28ba54f4291862f26360934aa6c033045d552e2d68786aa93)))) (q (q (ReplayFast.packedGroup 6 0x47c3e38307002e00d4069960d2bea45248a2860b0c8a13241e4406f860e005c07e8027003e00d420994b1228a01bc7f1813f020a024c29f80d30f560fd41fd9147229214040789656820b04fc00b81630c1a422c8a383f5020901be2098307002e03f4013801f02b2024c069806f0f560fd4ac5914680df043c8278099003e104c0138159012601bc0a38149211644f4078883701d636fc8a48f0709ce14248a3839d29d104567b58dbd1b82045409f814b02923f8c8a5913d0fa653aa08ace83022a034c3e7c0d51e0e178e01680d0822b3a0c07e8f6b060e02dc8728017006a1eac1f98115086a178c1fe96488bc73dac05b90e51d06045421a830701fa005c3d583f3006a452cb2483f3006a36f46e083f507f6451c8a4843d01e253acb2c908a845b10d41f985ff076e0f248a24115860e03f400b87ab07e6047c3e387e90f6e009c00f80351b7a370405a80110026026404b904f1e0e043c08b81151fc61c44116914b087a451c3d683f7228a4524077809302ca44f417b82010bfe14e632284b3079108b607e8017023e5834116962722910f66a75850b0a7d0a8e2f181630a850a662099660845b0fe41ec41db8532199415140b79ed602dc7f18539060e08b4845815503b6005c07e8027003e1f3c3d5914501a6024c91e8411228e45243d680e108763a0c0c9914c8a7336f46e0814b0292452c89e85390fa7142c6df430780660c1a116cf6b028e076c00b80fd005a00cc11683070f5614ee06b83db81a23c1a183c05300a2451ca659112845b3dac05b8fe3021e413c0a381db002e03f406987ab00a601340d483db228d076e05b8fe307e60c1c8a387cf228a0ff41fd914b229205642849621097a14ea05bc1db228e1f3c8a280b707fa452c1fd914908e6453c203965d01e3058c07b9620816f076c8a387cf228a101c7b5813f009e00f400b8027006600d4116843d0fa6021c06987a90f6a20fcb2a908b01e203dc0758e8322923c1c05b8277042e0864172925a907f00b4013801f006636f46e08dbf26ce0bfc19e47d3803e48f4306c1632caa422a116c1db228e1f3c8a28f6b027e013c096801701fa007c019914b045a17fc304860d042e1f4c41f923d02ce075408f87ab0f8e211441e8185032603141df914d2b2e4c7421d84e3229215ac2378566908b3a0c07080d52c6d20fe09f804f002e03f406987aa8fa704fc027801701fa1f4c3d54837810e03c407b8e83087e4522306c22d0c1a17fc7b581db228e1f3c8a2813f009e00f400b802d003e0bac172821529ca0c3c3e3883d25a20efc0698435247a031c0b08e8301ba422a116c1db228e101c7b5813f009e04b401e801701fa00cc10d82eb05ca53943e087c70f9a1fb496887d324ae1864313911326c604cc11684ed01960f6a3e9c01f01a648f40b083bda116039406b963683b73dac01a830703b6452c1de963089e303848a443bd89de04fc019839d07b25394175821b0bfe0ef4114883687b313bc3e0822990820f520edc30704523dac20987cf228a076c0968027003e00cc069809302ca08bc9b141db873a104c09f804f007a005c019879b0f5221043ef83d92c42150c2da81db03a2422a1ecc12d02ca4d8c119861907ad0c1e1fa87cf228908a67b5813f009e00f400b82292296104c3e79145073a0f64278914f0fa601cc41f83070bfe0ef2183c033060e086a3e9c027003e034c04981632116039406b962f22910f661ce80fd10890c1e1728f6b0452452c3e79145073a104c09f80fd1b7a370418392570c320f6427384f10a4217648a743d982661f4c1ec430785ca104c0168027003e00cc6df83070c824d9c9de47cf806a5312114c033006a58c411487cf0f8604fcad894e50bfe0bac10d484582661f4442283d4acc706dc78355b1873a08a4ad883bcaa9b068c8274017802e44f411c823f2a9a444ab30c16301e1597e3078640acbb06bc8454017802e3f8c1cb965cab0b5614298565da11606b41c69142acb7059419e56599fc65956b2a84852c99595e8459655835e453ab29c461263959461ce83d4ac9f10341e55631a98a4512b02c40707e156060ca829e9b7f0594209853e9b7706dc1edd14f090a3c1a00bc23907b644f40ab801706790f6e0848f6b047200cc01a823f0486444c87291510466189c8a394c5228a36ec0ac81552296422c1ed84eb2c9e453a6ddd151047200cc11f91130466189c8a38035048643946de8dc10c4a53acb0294c5228a0e74175861902123dac038806d01fa04843e0884107b2139c09c43db82123dac038806d047203f40198dbd1b8208fc121911321ca454411986270c4a18648a394eb073a58141ec82eb1b75005e0ab8017022636f46e083db222608ec87282ff0e8204e21edc1570212454400b8627228e18641758f6b00e201b407e813909ce0f6c6ddd5811085005e8a882eb02123dac038806d00d208e407e8dbd1b82005ca7587250c76190435e84070822104c20691472292452c8a281210f8e211c41e8493087610fc8a68e830326422c2e484ac802f0bac0848f6b021e413c0888239004e007c379830f0626055c0f98017012636ec0eb908a9b77055c0d496310a2e453a00bc07100da03f46df8dbb080e1044209840d228e45248a5914502421f1c41e8493087610fc8a68e830326005c8454539822600cca7582ff0a71) (ReplayFast.packedGroup 6 0x31c4163868b18725534636867b2b0a300ca0595912b6252fc39b8bc8ab630de4592559185ae2f22a05c36328162e12ac2d4db18ea19fc63882c70d164b0c61c54dbaa9a536c636554d8cfa1a14a74cc710f1e31d290ec555243a1deaa6dc67b0e421dbc3c78c710d02162461c54cb8f1e31c2a62c78b18ed52fe323864d295d52f62098542a9674d1c63754b1879200c406354a5849e085aa51c4110db2528612b8644907f170c41f546d878e0efc1e547d1881a597a002c4eb0b7a0014ac88530800b13ac1ea400380a613bca51800500061f440994ad9842e2b6410c53cd8cc61242982c40d2941496e307821aa4af04040a5811ea4671a5c36e522b808220ec3d4800d0771483e07693948f7351b43dc514d85ee048a8a3c219006e53128a2c65d0cda0a6a889c8030fc110f607a843ca09f095c91540ab815a02ac33c4e8381f2095c36c82cc9b83402c0d98eba9b7f0b8c01c4dbb8d6a108c34a867890d718f40be8038908b0554982483f87f610ec41ed585077120de3ad93cc8fdb0b8c17292b28fa71624a4f47cfa71649343e5c17702e64a4a3d8c0ed23c5182e12881da8bd71a64acb453ba7a21a8437d876e8a730e449f7420b841607c2231c46308ce1a6cac344f18cfa18021ecd2c7241e17421dec4db0b5a15920efc67f29ed045638a9558815f09bc057410584c62302037c6b30c5101ae09f94b280330f1cb2383a50915005e037801709ce04147f1808d0271005e0ef81051fc604247b5803d00de024400b80fd0032451c0359151049a094c12c83d92226439489e914b00a20bdc09087c70f964b4443581150a62453c2de85b72292453436a95cf1d0611dc06a8f06845b4c34b1f406ba2a200d40828fe3022604441de914900d6077c0848f6b021e413c0378089002e03f4016824d04a6096488990e5227a0bdc1ec914b02421f1c3db87e928fa57e413b822d2c7e0ff47419145087b114c06343d9820a562c7f14019820a3f8c037808d012200d46de8dc100320fe41fa914b228a4544a5883d8803301bc00c853b1e0d0ece0d4904e803304147f181df02123dac07e83b300320f54a5f88428767014c0ef81051fc604247b5803d021e413c0378017087a0f541ce9151228a094c12c90e5227a0bdc1d992d10f8e581a1d9c1df020a3f8c0848f6b00de022400b80fd005a036c06a91491d06114c063812104ee0eca21ec1051fc6043c827809b00a6077c0848f6b007a01bc048801701fa00d442188410f321e6c1ce80db01aa45148a48e8308a60f1a0efc1051fc604247b5806f029210f489e410580de0234048810509ce077c0a284f083bf0414037809109ce02340ef84f18a7e452a276d61307e1124e08b94bc83bf0414027801709de13b48a3914f022a12142398f0722920ffc0ef904f02163dac01e87a90f6a592c278908a87b7025c29c41df820a13b48a784ef228e1214b314105820a0f6c89e410583be124c7b5810b209e06dc0dd810489270c9c249914b028a04b403780fd023e1f043e681332c4a4d8a249c4932116077c2f5940d00dd14e606a80b487b710f403741df8926422c8a481df027e050c7b5913d0216413c0dc9232877f1a6c3094291852219e20efc1df1ed6042c1ed904e84030e74b1d41df809e01bc00b80350a721fa430583bf228a4544126825304b2444c872913d03be0bdc10085ff2c9d182e06d8f0700de14ee04485e28a7303f4af043db80de022401681b707b513c60c3914d030a3a0c22080970169124e03780890346413cb258538887b09648a843bf80820fec9684229880a024a037c06f0452422c0848fe3021655321dec3f307ee45448a38dbd1b820fec1ff9145077e452a114c06f02b608a41de9620877f52c421e8710877b042c82781091fc603acb3142298452452c2099150845301bc0848fe30216413c1149147037636ea114c06f077a45241149145081a4542114c1091fc613bc1f9839d04521ec4b2043bd80de056c013801f01ee024c208915080df01bc8a8430780a64c8a14cc7bb0457215c253411588e612148a480db1e0d0416b17914e81e30264b2140b7887e536cb21406f9ed6009c03780b7028e052c8458299229502de03780b721ca3dac013801f01e2452c20982992116041404980e92c990416209801701fa00cc0ac8165227a0bdc09087c10f8e1fb43f4822f22264d8ca5240f180de0c1c7b5801701fa007c08f87c10f8e1fb441e8105022a10d4078914507fa57d424983bf0772451c2ff8019080e48f496586412226186411583bd02aa05849b141159ed60c1c037810501fa005c27891492c1a03948458193229a170c08a8407081a451cb1a9144822b01bc0c9914d2c4204540ea9145087630e2278c0b700de3dac1838105005a031c07e811f0f8e005c2089621022a4514afa860d09e2185c36a864489e3182c278853a8c1b104434e86cd0c89182e37d86f902aa061408c453ba116066c06b8539a72a3c1a278c02d032614ec8454115806a0f1a082c01701fa034c07a960d229103c607e811f0f9621ac1838017004e1174229914d229258341ff80db0b86034c0728f070a624b5484581551fc613b42779633229d01be7b583071d060454037914b0296041407e811f0f8e005c01a80f10f9e5834afa9149228a182c29c4105802e03f41f9841109e21eaa078c0fd0296)) (q (ReplayFast.packedGroup 6 0x5a5cb635729906e0b8426e93f12d8e05dc1069366ae4f1cfc28c572581d6478ab91c1db032a0c2ab90c4e3279d5c7e2138466a89317d4a24571d8e0e1c2c6dd571ba53e5c663378710a53f0b8c94f57178afa5be2b8acdbf0e215c4e2168568ae23125c2f8570f8d3611920ccc043008a0662b86c05900b618bab85c6a70d815c260bd966c914f0894453570782d259b2b82c6a70e5a1872a98c57d02f654c2b81c49f01ba1b0cb80c651088d5bfe0808120adfb1cb43a456fb82d25be621685a50ad15bde21984311b7e00e4104830cadeb0ec4a8a56f3818603eab78c6890c015bbe396861aaddb031408192c091a3234418555f789b61c42a1fc72527be50cc10a943f270257dc20681db0182497ab75c03707865a22a89c4172a251f4e34f87d2add3023c0468644adcf441ca85d50b0d7d5b9632a9314ad0b18acb42862e912719f44499656adc753ec410558bab161232b6ec585018a0754b6e566f85c659bab70c6b70e7a18aab6fc25b111d21de085812a90e31d4c4388877262a4bbc32b834c83ab075409496aaadbb1a8c33694d12ae2577410784c0adb716a49f756d9a1be3bd40e28fc8acdf09acb3756d78cc619dc15056d5876211aab69c3a72d915a762fb869d27be5a74b64446388d61004231568dad1a0602b68c0470086076ab67c18102160682b66c0c3017a0342b63c8492d8e184ab65c1b31e115b269ef94332d8f10341e356c5896252d2b61c03503015b062498180a87f1c94a1f56bf83b6062418556bd81e6031ab5dc30b061e093c3928218ad73425c81981bb1f6d5ade10482a0ad6b062418281daad673f0c0e28eee9dcf3b9c7dd81c521595ac67788fc5038a436a6e0cdc1035e06ac78e56adac1a5ab2b57c20f06155ab68508fb9038a3b92b06d60d1ffe06cc75c56ab8b0a03140d056a9a06a42840dd8fb89d4f3cf47ac81c51d4d5a9e0d98eb6ad4b45a40d78feea73708949cd5569a27e06bc7f0529daad24a741ae43b38766453a905c7252415542633e9508ad4719f488396a1aa161b02b4fd38f026a04a4187569d874a19e2b4dc65d0cd61182b4cc1a101e64d82905c69b0c22482c3095697841a00e2115c22b00e55a560af812aad27016c1f680389157125c235485b90b622aa9cfc66d0ce219dc9cf48d591aa19dc2b45691a636148aabad5750c8618429cdc72d0d4e18749cd874885131a0c144568f88d6119c024929aad1b00c4272568b8c2647dc30b520b841a482ab44c6172aea085ab43c72b0e6a31629d1d341099e166c9d188e4a8bf1c5c33e950f2b260ac4474945f05355a162038644901f098c16b822506420ab43fd880eaa231bcca8853bf84d64efab41c37317a55a06997887d0c0609ec360567faa8e04e40a9830eacfb194c940567b8e561cdc5e756798d0a1c6c301529f8e1e0b9494f856c8acf59dcaca85670ad2138c2198038acef13842188564aceb109cb39c0c50d4611a29f9c41b0aea4fcc9e25671806e0eacb09566f841207c2b36c2e1271559ae26280c5020611ac9b688a48983131c26056698cfa4cbc43e910708761afa40bc12703350adeb34870f0ac90ad6a879593056a0adc47488170ff6014402682aeacd315a42b286f909c20c34104959490371d8c976881a902f564c474932f220e239c43c950f0e56598c3a381512bea205c92256678d2e5996136829aacc7525cac9566184b21912a87c6a90cfa543cac9549d89625272b2fc7630ffa5152b2ec57d275d59668ff87fd2895595e38f963aa5771a5c21692baa9571a8cab894ab053d595635586b1191d5936343867d187d54a6a9486c0aa0f1a2438f963b2a0e515aaf7c67d2bde4d1ab25c37f2c7651fcac953b1a7624a02b24d4f725da5132a8dc2d306c2546ab20c2c7165558ee19496378e621d22b08c1472c2152a62fc94a8a7e31d6c9f854658eb65192971c75b25c5488e2fa9222a3d71d3c8f540ad8ce602b29e3c67f278d578633f95e0ac331bec9e8400387f2000a41ec3fd107954ee1fa9618a4ab197c92a54cd82925332650c69f19414c060a79300a6d31d6c9b451f18ea647c2a99c7372a6504563958114a41b168490648118e7220422adc55b2a7521d62cf88748ff31aac3fc48d1848e2342b12c2d72c49584e35b9612aacb1aa4ab2514d82924532422c0571089182e12a860aac0f0524b0355c584765712b1ac147023d2b362c68accac671664a2a56318e5a4e32b17c40b0a7d565e34d95968fa3094c3e8525b84a6496ab0bc2512c2d58ae0a9962a83ff094c0ff547d847651f2471c65f11c5441e33e91069ae7197c6b954df82ba537a067c0d5019d51ee127947aa91f036ca4744ab81ce12aa54fc67f153d2b4e33f8ad2917f1ccc45f48b78e6622da44bc753112d545e1239516ab0f1004ac3562788165692402c73d10094f7e39293dea4b3011c92c553386ea54cc470562584be0dd41a256138e7a4e9a8f5c5f523d64aba056c493015a0602b06c1ab035e3c529e3d3c72ac936fe1728dbeabf34a6c979817306b957869d89564ab2f1624acb52f5818a17dc21391fd08d219e40ba817907864bd2ad8c16923f9564697788df0ec956163928215114a55cc137826b00720b940938312aa9b160c2f554e9884e16042b454dbac8e18a2a05d40b154a1a3434194e8a817536c63a867f18e25314a6d8c750cfe) (q (ReplayFast.packedGroup 6 0x17ac3c8856f2f862a94c0e86e310e960764f3972b0e6253fcb1d8b84adbf0dd4a99959311ce21e4474932f284e1cc416b87532dbe60742f987172cc6441cc109315065a0e84267883cac4b1c5c1ba959311ca480447486a90d065892c0ec79118d95b7ea9984350f225b7aa99d4272a6617ac3c787910ade31c42c8921f11ca4a849009422a9ff50cc10a93df081a1d24193830b29fe540aa99d427303a164490f88e710f260a4a9987170f1e30fc3e9963b171560b63358468b05715bca115829a84e60742c8921f11ca480495085712845607e3a986b104c6223ac0ec78f0f2231c2a99c78f18f5509ea13981d303e54cc39093c3186e0dd4ac9982791d2608e43e9520aa670dd4c118c6113b22774a995823893653c4630581fa84e6062c07d1e7301d6076a13879118bd60663c78c64abfb1c64b1d553386ea564c474932f11ce1cc416b87530be61c5ca87966329e2441c98a80e7065a0cac25083a12741509e1ba87310b065534a13869f2fa6484c3e984270b1a1584bdf921f04b6098c12f88e710f257f4c0c945f164d509e3c7954d0b061e441ba95fd0d52564cb6f88e911ce217cc0f81693046198c33d86a10ad615a4c0e84cd09b61634a99981b0e62509c629582382d2160c9029822b03f0dd4ac988e52402239c43c858305ae0d3412f981d0d425e043b7981f0e2658eaafec78f2a9a160c3c8873105ae1d4c6388c7b0be61c5c2cc921f11ce4c5426695fd0f221e3c6388599243e23949008169112e2caac12c6f92bf9608eac988e710f21cc4a4f876f303e1c4c19496570e96149c62956df86ea564c472920111d21aa43a98c6d28165b7c38b9625ad025892b6fd59311d24cbc3548c6d1872502c55285f329e2441c35084372dbe517ac10c7170e8d607e5bc9807170d54ce12f96252a664bbc35488ed301e31c2c0eca99300e2a9ac0dc7172d016066553965714dd605e2ac8659118d48761a686530cb24872c0ac2d7069a225c533c25f14cd604e38b86870c05604629385cab01f166490f580d8ca21562c05c7310e2a2382c04c59126f1601e24d94f0b00b1bac2ab54bf87de148a470c2d706ea52fc3b188e12fcd600e2418678b0030224043833cafff19b49d356af83065abc04957fd860a0682b3ed67d06995fee0859694aff31acc31657f782d2041635881049963169c65857118e8e1afc2929710885302f42148466afdf1a6c94d97ef00715fd63fa8286aa7309b4a9c57f382f65c5abf8c57d24115fbe1e18460ae5f236c948932f05625cbcb3c57ed884e160415b54038652500abf5c6912d2f1c94b4b57e9ac8e584abf3d4bf276123864698653244a2382bf2c2250ff15ee61319722a77b17e49de52d385ae0d320ccc17b033206749698077018d0446088813aae470d149768768aa070854b91464f8256023410d4649af72192432795030ec15e66bcc92f4afc71aa4af0572182764ae4b90525b84d6496abaac5812ea95f862c193aeafbf19fc3b057dd810e0b32b5dc3952d755f6e16392c2a81f17cca0793c4afb30fa41d757d78a86147abeac37f2b21599e1639666af575eacac953bd89b64ef2be9c4270afe5d6c37c8564af7f0dd416b85650ad616340b497bf0eed5f46112881f262e0c82be7c15929794c3e44b930f268d5f362c0973aaf970d9c9d857c98d524f1abe3c4db0b565f16bde9204af87097c463552baa56441abe0c2e906b15efe901834caf7b1d041f7953d2bfe148abddc653069948a611297048cab196432a9229118d5ee63a688b9262a239446c949090e30dcc16b816f10e14d7639592c68fe71fcc9ae48098566373a17ec1fb28ae202417e57b787064a02badc69f2eb552be1bc86b104c652babdac2b30d815ece159950e85df0bbc30157b1869a05a4afe57afa44a222ab72c16f0ea6511c438881f2dca1562bd6d54b0cd60ef2bd5c8e52402546abd4d209030e4812bd3c58124115e96336829eaac31604ab05491a9221d82bd1c5a116655e861e183aeaf3f05e4219856ca7674ecca9e579d8d2e0a7abcdd2f5058e5e6633692c0a68b0d9412f868d26895e5e9b688b2af2b1474ad98522af271604b3a48bd86c622f2bc8c67d111d5e3e08094ccaf1b066c0d0809f03015e2e1bb964895a72b4c3b057898dee17dc92c830caf0f05ec9c5578581de4e52bc1c4090db95e062c194b6aeff097c40d5697ae565a5abbec1f100715dee2c69404aef3136c2d6856caeef19dc2b5577582f64812bb9c047008a0c4abb8c58324115dbe2d793eeaa971cfcaa5576d82d24812bb5c3ef0e825da635c93a6aecf42347f281ab1e115d961af97638e061e1abb0c8dd26e90b7e35982deaebf1d049f854db8c62517216fc63129b6184216ec2df05ba1e5c3f181fcaebb05bc2cf944f0aa5325e2d08c968c3f089430f575b8afe1dbabacc6b509661b72ac8c6b12501540ea8188d2917b564445e57578816150abaac0c503395d4e34a804900865cfaba8c0ab03015d3e0bd9212ae9b05eca16574b884e16041de57498c621b72ba3d6cd26a15d1634a84b329695d0e0c5830aae833c9480981ab21715cfe259973d88461192b9dc4b308464ee2b9cc2e104da1f3c45282092bf15cde20483ceae6b171c8af5693ad264e9ab99d6d708d15cc6158972f83e6076ab96c2b10d8d5cae02480470c2d5ca62fb9728ad2f) (ReplayFast.packedGroup 6 0x47ae2ca91eaa5ab4a040b497baa3d7482461a4b9f8e62077c1348715065a2bac58a4b3f8e2a1a141a18c3695d72bac21393d72cea10241e583a72f7e096c131964125812bae35180c506ea1a141a185f315d65f54474932f303e105c234979718c92bae1a1973b167d09a638a81df06ea1cc413489018d161532134c86504d230ec2c08c6090f712cc919426990ca1cc4134486583be0dd4398816f285520fe35a94208af310b42b6454d8aee152e2cc9404868f5cec5cf43438b2215cca02432d8e2a077c1ba87310d52564c33f97c911d2239c43e88792a0909a65938c3b18c2098c21393d72cea5efc20484e10795099eac988e710f253c42e1982083bf12841ba854d2b2623943ce826704d2077c63a426984ce128463a826904ce21d455242698942099c63a83750a9a1c5416b87312b26239c98b832504ce09a42bc97c90ade19fc474887d0d520cb40b48c5f13ce278c5c28c6d0d3a5fdc336867723f90cb61ba854d05ae1cc4ac988e7262e0c9413382690af219fc472920111d221f4354834d04b62e14bfb8c6c84d305bc16b83750e2a1534be4867f04ce564c472920111d221f43548105069a096c57597f7107d099e1a1816f06860dd42a6959311ca480495082d7069a196413386e30b3e1562133c26705ae0dd42a6959311ca48041a6825f0cae19341a383430e62239c43c8753262a133cb1d836d10564c4c196426784ce0b5c1ba854d2b262394900834d0c9a096c082879d11d221f435494f7303a152a133c2d706ea1534ac988e524020d3412f826704d2195c326834311ce1cc43a9887b0e2a4c5426b84d5099e1cc4ac988e7262e0c94480879910ca0cb6ac988e710f223a443e86a90e621afc3a3966307fe0cb4298487b85ae0dd4ac988e524020d3412f863589422aba192c051009e0c922a5c34303b20dd42a6959311ce1cc416b875310f618d438a97c92cfa15bc41f81690a96067498a80c50be630ea41fc3752b26239490088e710f223a4997873105ae1d4c082834d0cae4c5426a84cf164e598ca78910730420cb441f487b8686153431a8875154e241448095b08c6b0d0c0b796248873239c1d2c8792bf90d0e0ec83750a9a564c472879d0e625bec38a97e30cfe5f24a7b856f10f657d4c178169068606740cd80c5018210e461b8b7927be5b241d283a72f7d10e638a83752fc60d0cbe4856f0cfe564c474887d0d521cc4b7c943327be5b24094802b074a0e9c96a86bf2f7e18d421c91eb18c55be638a837502d25f242b7867f2b2623943ce94f72df22e0ac17c3752b26239490088e910fa1aa416b8105069a096cc0ecae52fef5464a8655f590f65bec38a854d06ea5f242b781d92b2623a435495f502d2067406297f72cd227042bc57f78e2a0dd40b497c90ade5be463055f590f65bec38a854d06ea5f24ac988e5240223a435482d7020a0d3412d8b272cd215e4a2f86a3138121eeb7d87150a9a0dd4be4867f10ea0764bfb45798e2a5f24ac988e710f223a499786a90e62543cb3194f1220e6084b3480e7065a0cacafa887b0af15fde551856f06ea564c473887911d221f435487310b4a5c42b7dc4a12df631a2b12c4a12c495bee2be84a12df658960828b2eab630dd4ac988e710f223a4997873105ae1d4c2f987172a1e598ca78910730424c54073832d06560ff426792688a9f0b5c3a997d5020a23a42a788e6aa6704c453854278be61a1cc0f454fa62a153cc0f454d89420dd439882d7284e56c42a68c8d13e227d4a08980b10ea59f41b18aab2c4a30fa2a6d5b1284e12841ba873105ae54cc3c98c752816279c4f18aa50e2a602c2a68363187256145c2567d8d161532ad8d42709421cc4ad88c7518e2602c43a8363154a2e14c17943311d218c4592889d296556c625095b10f2632344f889f5187e602c43a836315565896ac28b8aab63128439884350f2632346329411301621d42be836315562e2cc0e9433042a4f7cb6488e7081a4eec21888790e9215acbdf832704c65904b5f542789420dd439882d70ea654ccad8942718ea31c4a058aa518da1c542a682c70be630e4960825b164a1ac4bea810511d2239cb12888ea84f12841ba873105ae509c3c98aab293a30faa13d7c30e2e1a1ca13854d8aea50149ba86490a9a234c8f392252cf95f0e3c98c7aab6354ccbe197f718e2317c4f389e3154a30e41638697084e16049608b250cda56c408257f783b21e4c6328aab187e5d54bfb8b2ab057321c9a38b2eaf87128439882d70ea65f0c2f987170d0e60ac63a8c5f305e23a447388e5262a1e7426693750ade60a4592582fafaa2c92c15c6870e2e17cc39882d70ea61e4c632857d303a23a44739315099a2cacc14c263303e105cbdf581d86ea487c95785a119065f1c62b57c398f61e4c63656258a9e4c52a99c875094231d4a13c7931919487621685a50ad921d61b2980a89430dd4a99959311ca4804950942710ea1284c1585ea8943509c43a859106ea54ccac988e52402239c43c873105ae5f0cb12981d29e2608425085c3243a1c5c1ba94f12a1e039cac988e9265e441c33e85f311ce1cc416b87532cc64c54196832b245620042a7981f0575607616b9447164d58961ba97ab2c4a2e1c3e98c3aaf87564c47292a12dbf106c2b892e490eb0dd4a99959311ca48044738879284e0b5cb6f87210d32))))) (q (q (q (ReplayFast.packedGroup 6 0x4e92b12c10f2c2f02940c055f5882258e2aebc49725ad56c63ce93c4aac716cc245553585d20d7a08ec14b02020472a91c4232a1b12cc230525da4ba4d1a9cbc75126f6133c9cb550587d61d0a002c3f9000953fe2ce9370a97f5c0435f5491a54a5d82a2bd67926574cac9e25421a64a575a9f4c0ff0f554f6e20d888ea7af1c34bc453bd8d365baa9dbc591276d19263488648a7571d649de53998d2a5cfa9adc68928ad4d560f49616a67f1c5c9cc53318112191243ac41b0ae2111a425c87510952246344945703f6224296ac1470f55487e16b97d10cad47ae0ec8585018a1a8cb55819d02165d425cfc36f06992cfe0b4819696371e148144aef86c22b7a575c38d06192b162d793e8958707ac11b4a9d87d64e9a54dc0e32e0515fe2bf89fb8d3e527a492c3730699240634c972a90f75b443ac85812f31177e31886148b47168c26d842d241254f42ef8c2890cb022c9ed4831a44a225a413c8810b951e8635386be8f2f4f14aa293468ebf03140ed42af8f420aba32bc2d7267d18d6131834489e71d04a5f44a1a6561d8220ccc5f0a4e313a1e4c26b045d0d1e1d183c884d34804950981683bf04c462d415b8a4e316a083c4a103be16d40ad810704d2195a192c6b5091d09a6250810705ae0dd447292010832097c0ad88c718d1041e0ad81df09421cc4432837502b6128408388e52402605447383250e2e1cc40b4887904d2077a192c37502b6128408388e5240260540b488e710be1d640ef85b50ee21cc41928581279e53a426684db0b1a1e5434a84b32e8a5c740618c5b273e149c27943258942077c20c825f12021ad40ad84a1064a1ac4597432582b61284474889d165e0c949a38c86864b056c2508c7f0c62239490088e90ff6041c0ad84a106ea2cbc19283470562591c15682212ff1107624d86810d8509a613487468833041c0ad8634864b056c2508c7f0d22310c16b837511ca48041a6816911d61e7c08381df0e62106420e86dd0ade125c19244d98d521afa20ec37518fe0d1c20c86912f7e1b742188409078d106663f83470d225e0c9dd4325864a239490088e9109a2abc1a3868f2a450d1e63f8aaf0d22546c3088725171d0c9620b856d0b1a172c134c527240a316a083c15b0942041c38b8c7f020e1c64389826902b6077c25087310d3a5cac43288e9113a21f45c78b2f28660d1c3588c43268e321c318951f1919041e134875902b6077c250873110ca1d7c08385810d46109cb3a93d7081256941e583a72cee5efc12d822388f219e2083c7310942077c0ad826910ca23a447382d706ea4c5c192875f10f6151413b8753165e52bc082836d104e20c463f85f3262a041c1ba82d713f6310ca138419083a1364111879690f71cc425081df02b62194473887590f258ea432c3752502487cbea93550b2a5f1c59c475f84d2056c250873111ce21e43af886528664f7c392840d00921d241938b2f13fe0d1ca80826329fe4eecb7b97be90cb056c2508b8e8ebf239c43c815b03be128439883290e96149c597886518b50d1e4ff95848447088c9454269868e09a40ef85b509424c7232bd35b243d09a613483478e6212840ef815b068e239490092a118d2508c0ef454b884611a21a3d21f2faa16445a142698ade5cec0ef85b5094222ea0adc15b10ea1c541ba873105ae09a42b7854b0b0224941a3454b84d2077c2da84a10a96162a324c6b32e9109a632b87150e62192421682688c93077c43a815b0c9215dc54c4347885a0d1a32bc64902b621d438a81df06ea1cc432b875f2f922aac43d89258d162a6243dc343280a4ac42ca8ac329b62aca3afc64902b621d40ef83750e621d7c345868515391d7e38a83431545195e2b98577153519260ad980b06c621d438a81df09420dd4398854b084e09a43af887b14de1c9448086490d36109c32b85f52f7e2aa4380863127564cc2480c5b511771dc43ca426986ea0b5c134487b8e2a21d4c0583750e621d7c55385f30c93192490f92af0b2a2aa4be38aa08c930b5c3a988e911ce4c54266982914c1152e0ad88751546077c0ad87310e2a21d42da84a129de152c323864d02de23022a5c3752f920d0c3b08ac511a6479c2a5454d8d0a2a9a2a5c375243e4abc2c685951586558c55943478c921334a0287610b1a234c2b691e7244a4b52196d53508c109a632484cd2f7e1594326977a82b70cb438a81df06ea1cc4134815b0ade153443d83470d16152a43dc69d0e4a5cac3a494ff064e540c16389f4868f056cc058363068e16045bc4865aeda04122a6c8c511861e748f39490868f056cc05836303be16d4250858b15ca1cc4bea88e9113a09a4196980b06c62e2c16392c10cda0d1c318934717110d1ec05836310f62e2a0adc71503be0dd4398890104d20cb4398834702b615349ef96c9074e10c4bdf825b04c654341638b1a8a9b056cc05836316f1056e1a38269065a602c1b181df0b6a12843b88731018a056c10a88b30f29056e21380c50a9a098c08297bf02d2138c0cf975502b604aa2a6d67500921d6434e8aef124a5e6a1a3c269065a602c1b18865186e1a7406283470e4a0854b9588b314465612134c71503be0dd439882690d0a15340ef8269117615bc9e2980f11a522ee13486850be60cb438a81df06ea1cc416b875315d62cfc8f5921f173e23a447388bb3051) (ReplayFast.packedGroup 6 0x5a044738c71165627bc4f9885f070647b45e68549083e10849a3931519060b6416d8cb10f32315c4219407026214a41eb84fa84cf09b4452966b008e27d4b6e41df865a23440ef85730df6099c1b7838306b205ec59142678aee15cc2a785b50e56233c39186f904ce526c9ea93a718c9526e2b7931d137e270c9d753a78a9e1cac3bb88e9113a233c342856f0be61c9439186f90dee1bd437997db0d2a4f54a778b2323da105c5e3934729361acc33c8271274e561ca8641df8e4623442a788cf0e562cbc1c18267191a512c474889d065a2f44c1586b311ce217c4ff89fd0ade16d42f986f70dea1bcc9d7931d2fb61a54557868923da105c33c827103bd23462a7832d2e861c8c597944b11d22274467838317a260ac473885f0e561bdc37986b903be234455792ab0412310cc0396671919234637987230a9e1cacba18b2f2896239c42f88e9113a2f44c1581df00661ae438986fb0df209dcba985250a4e316c1f7851f0c5e4e3c09a812911a15d4ea2588e710f21cac3a341df8d722f449d383d107de316c0ef852709f15d0e2a7872b119e1c4c342940526ff0e0c9afc38115f14856395935d28fe60821cfd1bb03623cda196c54f073e041ca2a88e50f3a1c8c606940917fa0e04467872b278a099c60486950e261a141a18c010ade109c474932f06590e7e2a788cf26be23943ce974328124f149a1839f176a15cc2a7872b119e0dec1338bbf16460d949bf892d24294dfeba989f0a42b0bfc541439fa6be23943ce88cf0a9e5d0c9e285730ade5024473887911d21cac1c18267119e1a14997854f0e5617cc17587130df21d243a396790c020c9c0a8852d03e6090c1d8830b073e2ff46008c090d2a109c90a818908d10e7ec0f8331073e4dfc40957438e462f429afc54f0e561ddc1bd8bb48a9f5d0c467935f0a9e1a1438997552cbe2f3a329c37b0ca55dee2cc944a8a9f5decba1854f26be302c1b28aad2f06234c8f38b2d0d620de42cc8778af0727dc4fc97430a9e233c3899377278a31042b982ff18cd5deeba1854f26be233c37c8b2d2eaa512c472879d278a15ccbbd8c66aeab4d7c2cc854eade305d40c59755061523861b288e0961f2c0c1ba8b0e8a9f153c63946e9ade211822a7c7930a9d194e3bc87770ca61ba2bbdc57727aa3102bb6c575188159ae2c2966aade3233c38983b128964d2cb7854818966108c35a86950df61be49cc8461032a0634b668585091e16cc28a83e929015d8625984230d6a4d4424596cd2b0e4e62baac6f90de60cec09a9794ad231be437996910a31153e2a7935f1916319c35497552ec259ec60588cf0e4632444fb89f9250223943ce93c50ade4ebabb0d75526be322c467872319221a142a78c670be61c4c37c8bcf2cf65f24ab2856f11d260a45965755a6be57861c18b2c8a9f4d7c2a787231175153e9af88cf0e461c4c2a797430d0a322c4fc89f718162f3c3548b2d06fe4adcbe495e111d215d462096dd2d022ab22a7c5f319221a145e7967b0a9e2cb2a0ac6a90ef14d7ea0a935f18e55056ba194151926233c37d86f32eaa5dbc9f7963d18ce163462c8573099e4f1446992bf0aa605a40b7835918155d564fb89f9119e1a14389838518162cb45e7826310360b5c1b28aad05fe319c2b9944725da4f12ba8c25f2e930d9440d46f18ea60b5c098873b0de15d0e3918c90a82b1c8c6488c930e261be43798c41282a319cbb7842d158a16bc2b6856f02d24dd44699225165a0e146058897179d505620d857519261c4c9ba88d3257e47ac62c935f2c7a31cc1c292e518154d7e3c68c92a3d716749af43098df21bccbb78ac50b5e0e34ba1856c85ff031437c86f70dea1bccbc993cf29a60c2420482ff06765d22467c8cf0e4a31f263fc73711c1233e63f872523d632045e58b27256e23943ce8107180a0dfc39887130df21bdc4678c7b0d6a5054636937718764aac553868d06864f5463054158e4a5f0c467cc7f0e4a47ac6408bcb164e4adc474887d020e30141bf86b113d627a438986f90cfe5f242b7941518da481c630859f119e30ecb6e97b5154d505663f87130e4a2c9c5e5837f0cfe4adc472879d020e301439886f906864ddc63093d5187547ae3928bcb164e47ac1c2878d18da0df4b1e8c530a42504ca0a51eb8e4a3014ba8872518fe301459382630e262f2c3c58c7b0cfe206c1b28aa705ae1bdc37a8c61288e2084977889d11be48a43b08c790aea15cc35b8c3b23d631b2ba8c72518fe2c9c131871317961e2c63d867f05ae0dc437c842d158a16bc2b6856f02d21d84976834cad5f4afc91291f08613160406294d32f261024b5781a1061204a4ba4c2c503b55abe0e981d72d5d5cfe35897b6a7671c4c37c93b2adbb1a8cb6e5731880e094c322554f8d72553ab42d517041e5a12b6ed6dd2e715c760c1839a833307649ea8198ae070b6c00d570187d2148ab7dc3852e995be6ba687850df61be40bd835d0cee15b2b7bc6dd0cc6122ab75c8d323ce0dec3bb56c18a0a1482b55c72d0cfe4e4aaa2c67f2e0a55143b04c7f8e4a1c8c63f567d81d60342a4bc72b292e4d72b3ac6bb0915590633f96792e621b1ab1dc2c7258158e6163979c865b12cc196536f8d1615c437386df26de4de2974c571250a4ba43bb92a50dce60229d2c0ab2d814a56437929528561de495286df0c8e)) (q (ReplayFast.packedGroup 6 0x153c467871302fa1c8c64a8c7726ee236c997981303e621342bb86850df20ad443a844718d6105c3f18b290b565bc49024b2998ee31742cb8b288fc748242b2858d16510ad6467817d0e4632543898c7726ee236c997854f302607843f191a1056a452436a9150856b02c40f982830569468639181e102fa325463b854f119e1c4c9bb88db265e604c36b86db058e46841418ab08fc702c42a788cf0e2605f43918c9518ee4ddc46d932f302607cc15887e283c3233c0be8723192a1a142a78713191e078463b93770aee126c46d932f109a21f4c0986c7297e07cc15880b10fc709f415ac1db15610786467817d0e46325464792070ade4f1446d88d910f20784b2a8b3083c305f4467854f0e463254342887d0e264cbc30083b7302622743a68a05140217cc17586c10d7e039c1208437111e07843f187e510821e949b58c5d04020ad4b778c88a6d71cbc2958746a40f07640be8723192a153c64788cf0df2481c6358575278a234c95f88d910f2236c43e86850e264dac62e85a7056a322439686a72e214dae8f58c6a856b05f42a782b525cf1cc45e942798e5a1abc30d41e1848209e40f081fca59f079c13a4b9f8cee1182594cc7718ba149c9b593c4937b15f4973484390861e3461c4843a59e2ca446787230df216d45fe93a710864c7461b93c502de234c95f92250aa64b944de86ef0cb22e7a421c5af0a9e4eb461a85270b6a148437c93a7137e2ca45fe92cf0de61adcb86842d108615b4aca91a506ca0c241048a98a75b1be42d697c4a74f16342c98597186e5f1461a52cf8e46310a594c723188605f43918b29188a4b3c3c6931ca59f1be416c521d8d560acc9484b29965205f462251ed8df21bcc2d8954e96532ca4b7d8c3699635c2454c4b29919e0e14402858d278a234c95f89bd02d250b24dec553099e2346b1e8c3490871ae439286f90de60fac1d795250c51168e1bd8365276106668f392b682fb06642cc854f03321cac0be85a3115232c462f8bc7256e23a4473889d10f24d1c15a88d08b4705f40cc859f164505f60cc817d17922c9495b85a111d2314444e97c7296505f62a7817d03321cac46786f90b42168c590973f137a481a2d1c54f02fa233c34281990b1a1cac38986f9240e4874bde856f278a234c8f3973f15f22ca41c092b082fb06642c6854f0e4627f44ff8c75165e2f44083837f181a32c4634929d02fa168462d85a310865a42658c59f03312f162cf8c5e84cb099460149bd91ca15bcad848d18b3e318a454c59f0b42313a421cc8707a25212374c6b509151ace600857318050a1614580df05091526121967889af4afc9da44d5820e2f12262c35d29ba5ffa1ebc585098a1a5439296c508465454b66958706490b6e1f4848a85b315bc0bd977728690ad62d393b284cf05340e892cf0661077e0838bcc83331c4c467854f0332077c175837b065a041c57c8bcd04c60ad20efc19903be1e4c2a78265820e2f220ccc2670a9e0994467819915160b6c16c8c0885b71a149ae86a911d22394997887d0f3a441cb3c86bf0d824f141d8843b03e6125c158856f17fa531c351846085b306640ef87931805099e0cc81df04ce300c133854f04ca233c34281990e561c4c16c83d70ee623a4b4082da87af1aa416dc79318110b6646786850e26597c5da42678a9e0994467872b06ca5bac9a1426583321c8c60687230a9e078e0838bd08333099c3918199119e153c0f1826d27820dbc16c826519190b669ae86a928be23a435196691885099e0cc854f119e1c8c557868904ce32349ae86a911d221f436082b3165d099e391819904cb077c3c98c7483c70664391854f0e562cbca2888e9113a0e0c5e8982b11ca4a8443e932f0d62077c63a82652cda099c35981e284cf153c39588cf0e461c4c646867d0d82598c30182b1064e07ccb5f42658a9e1cac3918b2f28a223a443e86b1119e2abc34487932f6a32320f1c7230dee59b434b8169249a105c2aa817b18d10666ba1854f119e077c3958199278209b41b7877711d2078c59282650f262caa132c6a928be59a43518b1483c7066437d9787119e153c395819927820dbc3bb88e50f3a4d0c95088e9265e239cb36816904da1a1419f81df0e26078c351945f2fb6099c63841e38d6209dc2a788cf0d0a1cac3a785f30e460bac389931d03c630dc130d66907ad078e2ba836910562efc4de89c103c6223c2a4841f08424c5416c970283c7196413082650ab2135426b801a8333153c4678685067e077c39582eb0e2606645528a6128960e0c35888e911ce4ec4997889d10fa2a0c9a38aa905b62a8c1b4882b0fce15d454c854f119e1a14395874f0be60bac389879319622aac55086c1099e59e498a81e311510b6e48189072cb906662a788cf0d0a077c2f986fb0df20b6c95e856f0dd2066459246e98e561d3c358825d0ee623a4447841727590b6e2a788cf0d0a1c8c38982db263a1ba42ba8b150d62512c08a88e92d021e4c61f46e98e464c742a788cf0d0a1c4c37442db8a9e233c34281df0e260b6c62f86e996461ac4a25811511d25a041ebc79318c90b6e2b7854f119e1a140ef872b0be60b6c34a83d7070647b420b84b30dd10f5e3c98b2485b7153c467868503be1cac1968773022a0b6c474432d8d521ac459542db913a153c46786850e561d3c2f987130ee6) (q (ReplayFast.packedGroup 6 0x60041cd536f82f64f5438783588cd75de4335954aa6d70dcca0f534182ae518a156c6af05594ce6350826d28f21dba995c57526e94bb6068939528494abe0d28f26a52f1aec24a48bfa55e4a5c45f52db88060fc290ec6e50ec5481e0be87590cde10ccb8a456d8eb25c642b651f182fa1d6426d85ad0e7e5c6cbbc454f8d1a5d42271c4e109c6198c2a751ed8be65e428f4c5f90bee19020ccc19911a51dd63ba91e90dca52b28f4d2810dbe1dd28d0c67f0ec50ab61b88657044a4ce41564b2982fa545c117824b06192bae1298218958b0b9c138835e920b3c5c85181ab2005233e1e18468911f05f45754843a57e479c2aa85530ca21b9c3bd4831a3ce4afc267859b301a4d023fcc09f00711f8e9e585548e471a14a1c46f58eb257da359c17d008e0114188463582fa0b84bb9955c8a9f10cc213969687af18bcb98862a861317048d742ffa5da18d2144c69d287d088677781c31f8501863e2801b00c204820f0c3852c7905f60be81e107ae0bfc11088cf051231c46048573278a234c95f92250b2647c459542dd8f0a40420bec2ff05ba07840be88cf0df20a246328b2b158a16bc216856f0ada4f140b488d310622f3216ec17d03c208843c58c0884f305bca2086ef0aa5078617f854f07ae233c342874d044217cc39187130612078462f8c03164a098c3558279263a30e49e2841b23c909e6342842304f215bc16e88af115a20cc3ce910726860ec41b2967315490b7635586c10d7e0ac415984972dda2a9213cc6ab278a487494888db154a0ac4997967903e61d7a0f0c713119e088417f83d706121a140f086b316124f1490e86ab11b62a2c948932f10fa0ac4b3c86bf03e6126c0ed80c517f907863898723119e153c17f83d706121a140be81e1263a4f1446d88d911a64cbc44e887d10f24afc88387990fc61afc24d8b15108630f4b04827883c30784467854f05fe0c2437a41e186120bfc1eb88cf0e4607849e2934306ca53ba0f0c7130e46233c2a782ff07ae0c240be82eb0de6236c46c88d310f248943cc82dd164629840f086bb04be0d948f4878685bb21f434286ab0d820b7415994ee85bb4cbcb3c92910482441c02086850e9a17cc131921d111e2a8c482841f08420b74a2347e38ca21aac9728b228deb1a8c06286f5278a236c997887d220e59e4b2083b103e6125cb6b84648deb1a142b785731646108c355846708d2125c1d896e68de303142acc6a32e650c2617f88cf02fa1be4562842d0ade0c242a4d3c503e6236c9979678893b133c0b78558888f1aaca9442ff85fe0f5e3c6817c85ff1c8c59782ff02fa1bcc39193ef06de31d41108c0d0a9e1c4c5e8873105ae0f5c6348593288e5b944109495113a316c8f6982a87af1c8c17f8bd118ea0884606854f0e261be4216856d02d2225c410881f113a21e4c1587992f8a316a17fc72302fa0bfc2d78c6885ff1c8c2c68c7502fa0bfc3918545044230342a788cf0be61c4ca4a85270de22f42110c2212df205f2110c17d0f1a05f42a788cf0e461c4c3798289044232345978c750cfa1aac1c29263278219b4557878705661b0445788790f320bfe2d88c5a8443233c34283d7051205f42a787130df61bcc1c2926306b24f04abb86650cda19dc13981730f0e0884592955103c10886467817d0a9e1c4c17f8c71044216c462b42ff82fa153c467871305fe2a9411085b115410bfe355854f119e1c8c38986f9243a0acc2b7931d0ae65a8c4f389e307620bfc01c43d7851205f42a788cf0e461c4c37d86f90de631a463289df13b62c8c355838524c60d649e095770cca19b433b827302e62a8c01c8787243a0acc2b7931d2d460ec417fc461056b11cc1d742898f1605f2110c6852aa107862d88b2082fb05f43918c9503c2311411080c5140e280c467871305fe2cc46358289191e595415a8c770ae65cbc9e242b582fa08840f0949d18890a2606288b30f2607cc63b96790ae64caa110c17d156205f44678723192a1a1438982890442303c1b282b4844305f43918c950442323c0f08c45119e1be49ea8c6b088e236c9e2857307ae31da223c17d03c2311437c93d5119e1c8c64a8685140e280c39287130dee1bd49978601076236ecbb0827304e25202110c17d04420a2612e8b3084431c4c39188cf0a9e05f41f386bd044207846228c950df20a241b28c0f27aa31ac598921d2caa15bc2b996a32dea31da144c6852686236c99787f510fa180414486c7076202c421bc4972e790f9e1598b30844305f44678723192a1a143898221181e0d9412f82b590362f4a110c17d0e4632542a781e1188a1a546478665119e1a1438986f927aa50d49318c6b02e605dc1b78b31243a595415987f90ade15ccb5186c1044231dc1d888af096220cc43c846b2cf20ad40c481f3088d0ad60be81e1188a1a54332865d140e280c39286fb0de618ac31783e707d61914129977c83eb0d9455841e183ea1e4c0f041f5886a233c0be8723192a1a142a787130df231dc9bb88db11b24cbc43c98130c0207cc15a849d086e1e6462e854903ea31aa3ccc72f25b515263f1920883eb1a149bb88db265e18041da83b73026234c95f88d910f215dc5028a010b264dbc97293f30e8e1d24607816902d605b40a885492cda1e9455881f50f311f8e2c585ab240a5f140c5844799120c2c1939630856b) (ReplayFast.packedGroup 6 0x1b0445788ad10661e74b3c934303e60c34b8149a98bee2fbc4be870d0dee0c3452449778bf22b7c5fd89771352373c3008db7054a2c1a4bbd23112ed2b7e4d480290f1e2a1c5fa8dcf05662c1a4d4c5f70bf226a468a8bfa924317dc2fc87930c751ace6ff8d7e8c0317dc300892117f617e45fc86b31a5626a64d489778bee2fbc4be86710e1a197c37b897694934cdc5b349a9935225f4b1495aa8d6717e43008bf30e5a17dc5f7892117f61c6c4d389a912fa381c6f0838f07221acc6fb8dcf1b2a07cc12280e32cf2515c99788cb0e8e59042e28bbd06c6099a490c60112fa1c342fb865f0bf217f437b80290f1e1e44543863b17d6381c1c783910d661dbc4908df71b9e365410c830f04fe0244ae88cff2b9e56f24bbc29b061a2a1cb2a8b668f9f34dc0db8d048f9701142fe85fb014a042c01c479782de164c2b993fa8c3b17e42fe824d0465180630e897d0c02378c3cb80291242374438686f70f9d1e5e4be8dd10f9625dc3cb926f2c811e5e4be87971ba21f2c4bc96408f2f1c346e885f90dee0c3418792310f2d25de4be870d0dee2bbc69f89770c420c3a4bbcadf15de34fc5bb838f1b7a25dc0718d7b02aa51dc09a810f1abe4814524497792fa374456f8aef1a7e0e3c6de8245176617dc5d486850e362ddc4bb88012efe0aea4bbc97d1ba20e3c6de82450c4234840a4897b12ee1f143d48df707e647a4090808d01fa04d2577c97d1ba217e42fe831d15dd2b7e2fc85fd15be2bbe11b8daa95bf25f46e882eb0bee17f418e8d3f15be04d404681530436346256fc2eb12fa37440848d192b5637da3e5c05700b23362300c6010c3a24843e54a4982de2e8a3e5c6710e1a2d74579836316261f2c1ae494ba64e30cc5778bb28d6725f4359492192fa17dc2fc85fd00521e3c10e863b0d67381c1c7966a8c0318744a5860112fa1c3435996411625180637b897d0e1a0c3430096ef061e0cfc49083872e3924864be870d0dee0c3c310860103ea25f42fc86f70e1a0c34918892102de197c37b8c9518d6160c3b746018dee25f4386830d03e619c432f860110120a7a490cd591a6a0c746ae48098e1a1acc37b949a8c0300a42fb85f905620b1c5a68b5d16ae1a1430096a12cf11f3e18793d70f2f188466c461d99a617e42fe82370bee202452486af044a36b41c783911aea1f3c6158c3315be1c6c0f995ef185a1e4c6188c270f2e171430e47cf9b56369c338870d06ba1f3c66d8ce904fe248266dcdab12fa36a438685f70bfa1bdc66d8189061e087453f827b1b2d1f3e386867106ba25f46d4865f04ee577414f8cdb0e1a19c41ae897d0dee1f3c0c493ea99b7062468d4a4999a617e45248a472c82301a66ccd3f063a36aa56bc6710e1a0e3c8fc48098bf217f411b85f700521e3c31d8db71c0e08941c78ad710123362669c97d0e1a17dc2fc86f719b6334c014878f15ae5c6c66c863b061a0accb778dce99b70cfc2fc85fd046e0894b8c4cd38bf217f411b85f719a6336c3429649175e5cbc2fc965eae5f17e4524897d1b6e36b41c79628ae3717dc2fc8cd315ae5be45d74adf9b2e25f4338870d0bee197c37b8dab05360c3456f5719870e36b24bec70d0ce20e348fc83952e2a25f46db8df71b9e381c1528b13160e0d0418f8d7127223542a46d48d1c6556862fb85fb2b415c562fc85fd2af95c4613f82831b315906338870d2c815c0e5fd8b6706c62ef2984c6670cde4c22b2fcc89044a2f4a4bec5f904b219c438685f70c761904a4a897d00fa0214209878f0f260e5c1c691f92e063254b2f8ab124f207cca2b8c80ae0731dc6f68c9506ca303ab7cd35b2f5e546ab7ac25929295bc612b91e8addf17dc2fe94b2add733cc2208e0a95bf4c9c56f8bb2a64f5bac99352798ce2197c93c56eb86ce0d945bb497d8bee17e412c96ea8f9f199c337870d0cbe2ddc4be87cf14fd37a66778de7087e37a2b75c40d0c8133463d98cd08f9725244a587ca9243248448f87caad570a9c6ba56979a6a340c0d58d52ad23104c8f45681849208c2b35c65f0ce20a6cb358dceace7090c1228d98acd71bdc386830d1bc236946fb82f104f629fab34c5f90bf614241f8565f8cde197c2b7846116a64c72b2ec577188959561b39336ac831f2c1ae4ded9bda35eab18c571199558a638686b30ce217dc32f85fd0dee0c34a808aeb252602ec14f4cd7821202749494adf99ae07ec56f55f78e1a1bdc1875525807e090c99147b3aa4a15cc3d95525997615dc6234b538bfa17eca9246018d561a9c5a944a189421802af4c0e304cd56c632f86f703261dbaaaec19308c15496aca92dcaa1b163c65f54b3849e0862a56c66f0bee197c2fd840908ce0f32a10cd8319e6358c06e81472841526ea8080bb25254e7608795e88c3b1cb438b939d0c39441617982f72209525620891e8a87b05f4bb9943ca5ff103c97f53cd8cba4f3200cc40d003152162c98554a793133c9e454818d161c54aa19374a8f31c54b5554518e7e136c2915297885a4a5aa1fc6bb08461252413c573104e4de6950879d26f21b8c99552d98d6a016c02a842325b150e603c807d0a85509635b873d2e19501e202840f09154f5602396288a47015c02d8522a79716f485a520386f6514490192868453016c11453b5826a5f5a9d9c42308a60e8c24753ad81e603e408153a781d6)))) (q (q (ReplayFast.packedGroup 6 0x48600a8d25024206446c141219c2204840d48d62824300540c58d24802b00540b08dd3023609141218dc315de367a00ac5ef1c1605846e98149002a350c07f884502421f1c09987e912c904ce07f804f1c1605846e98149007a17e42fd87c10f8e1f3496883f32bb20fdc70483f109ce04cc18e861d1b5d00562f78e0b02c2374c0a4803d00ae213c1c587c7160e238c686804d0f4a1f945f98d9f05ee581c0908d6301fa00540fe87f9135233ca3fcc5fd0bf6010c3fc4bf382c2046c38686f7061e56ac70948e387161f1c02b81611ba605245f98d9f008e4e746b1810111c604825f9c38b0f8e2fcc6e185ef1c162c1c427805702c2374c0a4803d05ee581c0908d63001200549ce87a500861f94679827d03f92fce02b81611ba6052408d8aef1b3e0bdcb0381211ac603f49ce808102692c1e07380e51b860e646c1438b8bde382c3f4838b12cb039c6158dc32d0236ba1c5c5ef1c16213c0b08dd3029200f496880531c120e2c2038e12871700f42f78e0b109e05846e9814925a2013468680531c1259a42428e0d1c2216f40288daf02c2374c0a485f7160e0c546cf82f7071625940e881d91b052c1e08d870d0bf21bdc9188310909f0fcc1ff83f7160e38322f7c161109e17bc6b18bf31b0617b60d481a50bd92fce1cc8dc317e6367c2f78d63020205846e98149108a04843e387e917ea09ec6f34bf5a8fa36bc30e8e1297e717bc6b1810102c2374c0a4884502421f2440c811b0bee2bbc18a8dc31b5e491418c83911bf12b5e04c80df016521160b088e31ba517be0b08dd311c6058408d870d0dee17bc67988451b3e0c446f38d73050629ba422c5ef02c2046c33885f70cbe17f45778ad7053e08722f7c5ef030a360a2f7c5ef01ba035c6798d0d0086015423d939d1c2206bc6a145ef82c2374c42285ef11c70bcc6f348458bee17e411c82451c26370c36c84110c7d17be2f78df9108a2004471838f02c2046c38686f70622367c6e18bf31bce09ec5374bf38ce2197c14d48e382c2046c2fb85fd15de370c56b821d062a09dc4718daf05760a9c9ca8d0c95af0584427c11b2bed21160b08dd302921f14091438b8fba1f0c8a64161871605846c1838d1bf217be0da81b10bdb384423d8d0c87131a1c42741618bda370c0b0838b07124c34337870b0cbe1bdc0c281871bce33cc2348e0f0ede09fc06f80b3012e343423d85650bde4c722f6c16107121f0c2fb85fd0bda33cc021809f28f6367c6f382f9030a360c0a3812101fa03fc94980571a8517b61c4930d108a17b46868097016609dcb7789a91b3d17b642285ed0712334c6cf83931b06051ca5c89a98506379a422c0dd17e517b6175959b135105862f68d8307124c346b1816119e621141c98dc2908b037c56b95d48bdb358c0a3884482c3358c2f68bf51b860584422cde702020e243e1812105d60be4acd8d9e82c305841c580f500860e243f2814b027e38346a1840f248e21146d782511b3e379c13d95c497eb0e2c021810107121f0c12a8bf50242052c09f8e0d1a86103c4224bf58bfa17dca3d89a99b3e0be46f345ed9b06358c2f681a51a1917b66c18d63071611ec0d48e1087170e243f2803d2e2a36bc0288c2b1352370c11e85ed1b06051c5fa82a71a1a577c61385ed2e2a36bc4d48dc3047a01441c5803d19e62b5ca104c279352370cb8a8daf007a01441c487e5185608f42f68d83028e382c1c58bf5054e343461387a910a64e540458087260212b470685b50a852fd6613838b270517b64d48dc307121f94b8a8daf18561f0c986866f0cbe2fd467981851ac656c40c98e0f08c24b7492b85ed26392fd60588ad72baa02e46b196eb030e383a56bc5f70bfa09dc13e94a71b3d26a61c487e52e2a36bc615930d15ae34344d48cf3012e02cc13b96ef17ea367a4d4c5fd0bee51ec6cf97151b5e0e243f287c31bce0be4ae282771352027c6b181010242051c5f949a98cde197cb5e8461031a064c6b18d83020226a256bc3890fca5c546d78c2b0f8601546698d9f15ae360c0a38c330086027494980fd1bce0be40904c33ae2a36bc1c487e51856334c6198d9e99a7015412a8389261a17dc2fe80472b360864a3d82eb04ee33cca5c95d5027e358c9ce8d4295af0e243f297151b5e367c56b8c3399e62fd66f382832b892b5e56b8bf51bcd30ae70585f70bfa039c06d80e101ca370c6868cf31b0651ec56b8de71b3e2fd613b95c487170fcc1c54389ae2a0e225f9c3931b050e2e2fb85f917e90e265f98df907160e246e1438b97e637e461580e3071530ae6d7823d17e637e46d78051007a17dc2fc8c2b0f4a0fccb0a8e129857051c1c5c38b1b052fd6b0a95d897e736bc5f98daf0ffe0e546e1823d17ea382c07382bf184f17dc2fc86bd0c76384a5fac5f9246a384a5f9c2a5072a370a5d9c40709152ea62fb85f91a552c1eb348e0895df1c3437b830f2ba517b62f68e0c95bf0fccb7895d895af19bc32f955d1b0126a60a3812092ef035c0718d088f9f1f3c0d181a51a0118063008977135229261b9837d162526a6300836f0ce21c348fc497d8d824a3c8d0497792fa1c3437b8977149200a454396ef15ae0c344d48bbd06c22d9a524cbfb12ee2b5c5de8a4917ea0b1c54396ef06ca26a2524c97715ae17e45f98b070d5e17dc5f78bfb0d0a0ac44be870d0dee) (q (ReplayFast.packedGroup 6 0x1fe6436937a8fe719ec342867f2e5628e232cc67f0ecd09e6972865904f11f360df81b71f8d1b6677981bb1d651b3e83882f921311b3681c94711f79189e14188f68c1326cc02e89ba890f265402e89a2868f1a14346890880c326344ae83291449017e9ad83610fe501763908900801b0dec16983632fcd002e028901f1fba002c00686950d360182006c00b203e0034348805d090e40940288fdd068e002c006869124b23f3c02f8e5f087e23fc13e8ff10d9e40c2243c00b001a1b34818400d809a3b1c80f800d2062121c1a3805f1cbe002c0268ec700a23f7412686070c1240747e7843f11fe09f47f880ed0599121e0288fdd00c2407a1a3c00b00a23f7480f86970d3a0186818824d080e189c31f405f809a577c763405da03a10041a3400d88ee4092005c00b011201447ee901f046a189c818400b809a3b1c80f8d4f1a9a121c8f1400980ba00340058009000e017c17c80612985168e34685a287b70914af443cd85ee3e1208ac6a90d0a1cac96388e9022a525c99795368717041c5b5422d808617f42fd87cc813b037404e822d2b9a08cc67f426799c6069c678409d84ce027453b4267845a08cc06b8d13013b02741334307835235c2133c0d301a108ce20886d8845b038c66d897701ca371411681af08f6372a116cd3d024211ec6ad81a91b9507f62fb85f903f903262fb85fd0472090410d8da080e7038c0e8406d824600fe3e1962c802b0c741334001802a589c00a87f90001003e2fb85fd2b7651ec99a4001801e00040368069047208cc00a884f2b4203242fb85fd2b7a34cc669959b04320bac13b830719fe52e4b16400f800208ccadf8cd2800338cc1198015109e568406480010b92003c07183951b89003e06480010466005442795a1291a0e2c619814f0bee17ec01f803d0f4a4c343e183cd002a213cad080c90b9210d422e8cf5016a003cb1a403f819200042e48233002a213cad0948d071630cc0a783270bee17ecae383cd1a0200fc67a8435045a1e92000c0150bee17ec60c884f002a5684a468233071630cc064814f064e0054ad080490bee17ecad283cd00fa1174ae6803f0f4a01cc9868857094e385467a963f1aca02d41ed80011a1e13bc9ce8d44807f00f401f803b19d63382619d71519b10c1e00a884f0bee17ecae34233802a213c2fb85fb04660c1cae38cfe846708e42fc85fd1bc208fc1198db6860f33cc0648c33002a213cad0948d0192037401d80150bee561c1838e1a9a03349c0c58d6499e7032400a884f2b4256f21c5c38b002933b612082451b4a56fc6f04ceb99ce56fc6764ce987fe129c9818530847708ec6d3496583a2444c15d484f802a213c4b24cdb81c603746754cd7829e05046a449658cce00544b280150192073c024805519ae4a4c04e80a50339336602980511b61335e00a95a50116178a3e5c7cb1c3116a62d4860099a75c5499a4c33829e30ae0a68dd6846308e4118933494ef0394af144a19ae2068c6a841619c6657c470d40c9802a03240b084a12b4a5b34a56429d848a53320b0c29d002a15bc53b85f70bfa064c0c895a501220e641cb95f7043630ac6e78cff1bc237dc6d2827f02c234ca615c5f70bf61bdc9e183cc819329dc0648d1294ef1fe400a429d802a17dc2fd964f1b290586338870d0bee197c37b81f305ee0c4414e8a7d02c229da613c25924bd306621a83cc97eb19f4b734bf3847a09fc153952c960f1a241b293488193005442780150192199c4b2c66f0716123a471c6670cde123a36cc5f70bf21b62427c4092b491b6636c933c8ff317dc2fd964e8f9738ac2778d4a894317dc2fd83cc871717dcac341618e361a14250412180ae043c3fc401582c204842ec8161024217a400a82998cde199c24840158716350c02a80151a4a1f2c14c438b8716382c02a80151a4a05844278e0f024216d402281092526025404e8cf32dd6038405a87bb10ae587470485ed880a59a21c5c1610bd2048214ccd6311c6068c6c1416191c6360c0b08d630bda0a620b0c29911c6360c09080151a4a058468681b30bb6384214cce0d11c6360c4278e0f024216d400a8d251c160ffc072838b1ac605840c48d0d19e65bac14c83da8717238c6c18965002a3494022838a92cb05a4471884f0339238e0ec812087170e2c0d28d431a1a015c66b484f802a34940c88d830316358c09081a90baa3842090c0151a4a18844b28121108a19bc32f86f71a86213c4718e0f0ede4c74ad68460908b1bfc385805700b6147a090c965024214146a1884512ca04842828d43109e383c00a8d250cde1c2c0c1856b101319bc32f86f7101126a632f86f70edd259600a8d252c56350c427896525ba060c4224965802a3494b158d43109e383c337865f0dee25946c18809831e20224b2c0151a4a58ac1c58d42909f00544278d2491c70054692804516a6213e0c888458716360a404c4690ede4c723e6c055287517be20795d08a8f103c2a0438b802a34940d181ab1ac6058468641fd8daa18ea090c1210cbe1bdc3b7866f0cbe04840fe84691c1e1c2c2b2931c83fb38440908e0f03fa358c2a3866f0e16159400a8d250ce21c3432f86f7031e360c6f3835d0ede16ec50d8c1919720d8c1a08365173637e4560838d101107f600a8d2502c2343470881830366360a0b0c0550f9504ce2fc85fb25b5) (ReplayFast.packedGroup 6 0x8e33b8464803f1c74bef401d803a01d4501401d803a250400e806100460ac415996d1122500760308023003a0ac402e8608803b177c24380230562020400f801d070a5b44b1e88f5026e24bc1b391ff11b2201c24387190102010c041833d124e0b44194813105f609f472a401d80c2007403f80d10bbe008c15882b3070a5b4424380810042020c117833d11f60ca41be82ac8c4f19fcbc545df80c2008c158805d0bbe182648c89448bbf018433f84870e32008c15886090bbe24a41b1881b2da2189a2efc67f0c120ac402180470566177c0ed88fc8c13249cbc5897e8bbf0dc4b24406180c2177c645805d149624f40118487010201fc00e802101060344117899b067a0b441948731055a0e144da8363289a487c40f880d14850ab678982a7223901862ef893d06fa266a011c4870bbe23dc011836f00c224f41c2899b136a2dcc1b1944d055a207c521931702621cec19183f18652322a030c8f70cfe008c2438061125619fc1b7871d2c921aac1c2897f06521822030c36f128259241c289b680471e3449b86f3010a177c39e80232c7a0fc447b87f3090e1c7435d80610b5e4be4216856f09161d8424b88db11b221f443c86c7191657f44cd40618bbe278c243871d124619444998a2100c228944c6939b143919464f184870e3a177c3b088d3257e1944645955114211946243871d2522194435588b1125d24de9f7858d2ede5b6cb1e88f713aa020400f8137090e1c744a684cf12a625245188937129e26424a9c4870bbe322c49e899b129f0ca448649499246252446992bf0aa21944948494d92660184486898c92935f7c491c57313b5247e0d881c31f6d24361be81311fca0e547fb480f8e72203a47bc05d13f9121e47b892300ba25cc03a89790bbe020400f802101060e3c1c2838d2da208bc4a68135129e121c983936291ef01d44bc878d12c601744b98d0112e2177c4b6867f0102007c042963d12b2150409b852711ee1cf4bb7955112b923de00e807f01a2177c04180850c8646e479a81c32055238618d91348bbf27dc03a85df0f1625e22efc78b0086011c45985de91830ddcb9145df80ea247c02e807514ae0d9c4a4808100fe00840238083010a08bc4d3833d065243bc88d81fb044a29042ef8a4680bb1e2402e42ad84c60ab2455c6ab2dc5189e131825f11e90f36397939680bb017403a8a3f14a61c5c3c78a4f0cfa25243558083010a1914022862712f222ac48f96d105620e5436088af1066180c1e6917505f23de2455c07f008e020c13b82b303f60b34876462780ba01d451f8a530e2e1e3c527867d12921aac022804711560c2c48f8327134e0acc304c7312a5101d603a89f6890f25b415988f680eb23044a9805d131224ac040807f0086011c0418487067a01d41668609147224244b382b3065244f487182831d0118264c4892b0e2e182431382b32c9623da313c08301020cf4021804712da24340fd832921de09fc73a4609931224ac95b88e710f20dfc395950f12da0ca49c64075890e041c495837f12a601d435096d12bba0ac413689bf2a1e1822243c95311c2121c3508d0e890f265c4a980831312021402e86450e56230449586b100ea01fc16689e9090e010c02387170cfa43b4a948e8d22a20bc431349e99312266a4cbc98913360ac4b68892b056623ea470c083131202144a9805d0c8a1cac460892b00ea011402389bf132e0ac415996d119a623f447b871706f22384b3182f105e63d924dfc98913e1265e4608075090e020c4c4808512a60174322872b12561ac402287170cfa543c360952906f222bc4a78833079a180a460c98912561ac403a8045008e22ac679830b064e230439589971336121c47d87170cfa0acca944997931224ac03a837f020e26d447e97b30c1123060238045061633cc455892b0d62010c489899f136e09744608397167d246615996d1123126263c7895380ea27f2470c2d3295d22ae02280472da20e5418543cd85e20f3203ac989132e01d44a989bf11c24d1415988ab12fd23864df89531312265c49488e1124d26fe4958953130a26244cb8043008e22ac15881db11fa041c48949978e261c6c60c89e89157262403a867f0d52010c02492b706fe23a4be4887d0ade22ac3614953925601d44c4899719e6240c33f86a9130a254c39b837f1a19265e021804704da55c24c4c92b0706342467989bf160e254c38e898913b6338c4f1498980ea19fc35480210aea268c95897c913125dac4cb4d09935a261408389f6960f01d43548b070cfe23a443e951d137d2c1ebbd892a80eb27c4684868b1a3201d4680895313ee24ac48183670e561ac49d8837f130901d668c8d09086a01d4679892b120627a458389ac80eb01d400f801d00465faa68cc043008e22ca684cd0913e1343e13695dc8eeb0d943ba4d0d8e3a5f2a684c04300924e644df4d018e3a254a2efc6910bbd33d60be92168bbf011c02485de94870084508976b148533ce0be933a8ffb4b1c3fe97de99d71aa41c093c699c7011402181d90afa0682329d22523ce16643294ce19eb23e4c2e48f9699b723a443e84d899a7246402e890891c31cdc4704c19808e012434d861694ef1aa436049bb8e364dda4d9c2f321e9268e20d8575274525de0fd945692031b9c96348ff8936550a436c27f21d5213e293872f0e95))) (q (ReplayFast.packedGroup 6 0x749ce4d19803a59025a9c01d16a5343e00e91f09a1b00749034229803a08a2684c01d2435340600e96dc907f007441f4cf3803a5a4a678c01d2fdd338e00e929c99a70074bf04c19803a5fb25b9c01d2ebd2cfe00e9728961f0074b9c4b07803a482a54dc01d2d31130600e84c08acf00742b34a57803a4a7a15bc01d056d294e00e95f88fdb00743f64a4f803a5612525c01d1b7d21ae00e886a948f007497a4a43803a4eba520c01d2ad928fe00e9594947700748274a39803a554a51ac01d29f9156e00e855a94630074a544a25803a4fc2510c01d28c9287600e9366942300749714a03803a4da24fec01d26c127de00e9364858b007416243ad803a0eb24f8c01d25e527a600e91e093c700748fe49db803a4bf24eac01d256526fe00e929a936f0074949463d803a18f24dac01d247900e600e80388127007404949ad803a1a5ca7e49a7887e39724cfc27f04f638fa4cdc27f04f639e24cccb0f06fe0de45dc4997803a103c978499581da4e9a344c689303526463408a9a80bb0b4c02e498d85c250f24c4c59125d124f638d893c927719d449d42858ae20a124c2c59d27f9260638a954492ff1c5c484497982fa48e24b9c13f29c925c6080882c92db0fd4b28496785c20212004c2830011258e26e97d892bb16bc94b495982fa4faa41bc17d106d254e0be9602929f05f4a80431382fa0c4a187c17d061d1c9e0be87268017013c005494d8b5a51424a4c17d267d25161bb96e4928305f4b4f487b8d3621ea49ec74d281d24ee332939e926f05f4b3f4507ab4a141a499c7412a9d24ae0be923691231c7c44849298e2e54aa45ec71d11790b7e34882de92331c5ca8447258e4a5b1a484c72b2cc5232638c964a8007051400140ad8cde02b2010c0412a75001e21f922b0f6a02d40038013004122c600e829328f6027cb5e818d2fdd168e3ce920105a653dc3268344833306649ba446780aa016c24684670b6610b424786b513ea279c02d8055091a119c2d9842d11f623242308a07091e19b435288b11212163496f88e50f3a168c015807d079627fc39089189193015402d8a07091a119c2d9842d091e1a94484858d25be23a443e951f1385168e9bb89c30e66534c48385a3135e05ec464490980b6015424684670b6610b424786b913d922c64f3805b00aa12342c68a0711f6242436f92c711d61e7c49489c3093615dc45849298e261dbc4ff490980b601542468a0708ce16cc216848f0d4a534c36f858d258e2424474491980b6015424684672eb616ca233c4670caf48244ef446793ce119c32b85711385195e23389e7140e015402d848d0b1a246432b841b124626ba48cc05500b623ec48c88fd2545246602a805b140e12342c680571256123c48c84170cee24bc47292a10aaa05a41ad839112524d32497d2df28aa2662495c6b50f2924a602a80570346249e0d28ec4924705bca2792e48caf26ac0b7975d289e50a432b49198e825c32489d35d2696441a233c05b00aa108c24786b90d4a23ec96c8a07091a16344fa846711d24b7c3bc83831275119e23380c5121324b443e89070d065ed2481c9df0ae627fa47ec07900b6015c03e86f30df25f5a47dc65d0cc6123a47bc1b103863f0247ac0ff027e1eb2460c6f30df2147a458c05500ae408c79681ab0b9d225673890cf087e43021a4c363069121261c0837b1301206e72c84412031203e0d881ad1d8d20362e190d0900f12c49be848d2bbe53423fbc10f2a7e4e523f9c48930050c460be831082af055c09a81390a2e53aa3f7c00119e210fc6fd479b89121ec232bc37b0dce1bbca2987768ca30ff491545df84fe2b5a243c01d2be90c1612883052ab6537a1f9c03b01aa1e6a1c9c08b0112190a1a3c71518cd0c3638a871d17190bf6397852730410bee15482a722610b3e7878f03054a3c92145c54903b50a1624d937b0b1e4afc43f981080bf32040fd871f0d120bac13b8a0505a6097c1b0935b00be0bf4448888b112a052412292250fee0d2c142828b02021fbc3d587c707e61edcb1f8435076e0f3c87f9527232d02160be830c8107036406f8e4a810305f4172831280ff0554999407590464bbc95288df0aae192c3b3404983b60a7c0f3821a808f0e349e84045803a015c99440438f1e323a010c041087e0fec9d0401d803a05f401082cf2ee5008647b80210e361a14024804300ea249c13188c100ea012402388f706ca011447d4075809223dc03a836500fd01d60238903008b0e54b6840438092011c47b856f00ea0d940228043120606841c996d080eb012401088f72686234c912807480ff012401088f72686234c912807f11b221e402383270e3658da03fc9410cae267a03ac9850cae24aa024c2fb1359011e9ff801c80430bec4d6801d00ea020403f804500860084023804901060214495834727be2904b68822f132a0c2c45982b106e20c9cb308a392dc21aac4078a34868f24ac47b801d008e01241a38487109224241b289950cae4bbc46f8a3b263e23da243c903068e23dc1b2892b0bbe22b430486510cae4bbc46f87630e2a121c51d4651932a1a444cd46098d565ed22efc8f724021e7432b87630e2a267a1a3c8f7003a011c024867b10920d1a243c047009200744248691282223da17dccf300390ab677182ab20fd018677a82a7210d017638e83632f71) (q (ReplayFast.packedGroup 6 0x9241175019adfe0d043e4882f06d13f2e2f5858900861e3c3c88fcb191631c45e6859928aa239c43c8f649f97010c3c8901926fe3f2c6208b15177e23245bc501998e62e1459288c917913f2e0218fcb11d21daa7e5d82300852bde1c1838115ed3e4e85b8f859e463de60d590109ecb57f45c546098d061822781d5e1150e1c64a4b4ef98e82147a77bd41526ba578274dc591286e3712190c329044a0c8274acfa5207206ac7694e939d2606f40d381b91d653a4e36681a503463af23e6c6d90f9a068c0d48ec68db33a4c3e686d89d273b2c7ce81c52085267e4cf8f071c860a0c77b4e91875e292a003c3fb000d3a3635d85b105b53a0620484ca9cfb0d9412f868d243a0d12491c5930ae2106c4914e798d02550273ac9bf2511397638e92fa9cb3133c2ce85528eeb097c3ba4e55a85e4ada144d3df28664e04144840d06760b1200ec0550039392e20494d69c8b079c10b4e3f8cd219cc2474e15807a572a1f8c3f117991f360d287cc9c270234bee4e119d9e40cc0d58f9e952f00cc0168274916b22d454b4e0f825a4d340d181ab1db5383685f84431cd912f63b88dff0979382616982d716cd2b0604884ca897b12f45604dff9bfe16442ca8ab29bff2b2c2c78abe99771cdc399873517b12a5e52f8a968a6b0ffc29a4ca781da024a64bcae1192e329c2ce8cba9a1b108c35c848e972b0164126809283d307a410e499b84be4b4a2cdc99b1a1912f62cd8ab4896f12f425b809297272e542c8859517252e565cd859b17292e665d38ba30b1e2e6264bc59f192d379e74a886d90da09ec1418e8a90db21b473e437595060dd45454ddb811602441664d0da20209f47484cc584fa3a4a4cfc99f1df209f4722405f97222ac402f8c0e993f2f341c08373008630b2570c5990b2e164c64f4a8787020e0c57048b5916a2a1a52eca5d06fa32fe1bb838317792976589837315c229740fd8b0096272c4c1c08af498ff411c0dc8fca86431cdc1904b779f5e06ac76e4b4f96d60b445da4b3f977a0b445bb4a5f8706297a571c38315c52a1e543837114d122d61bc837514b9228e35a95828edb1c741b18c7e8ed71664a0a4699a1fa45ac17b8f7a8cb70dec2cc816f252918ce17182188c3f0914991450788623432274c72f113621e4a24861b09d21d1a021ce090f22010a1abc3eb091d010e3c48507188a1e241ab8042879b1abc30f4357879a0b84319876d0ed60d5c28387890d021a644198ab119261cc4640865b166120ce170966d008e20ca34ccc7719260a1469f8a0716622ac462e837d2fca2cfc3a08c88879b0f343c48b908c670f343c48b910bd60d5c3c785070f12527ca5b86650cf6010c170835d02d2106c3198c731c1a2d6c56e8571114518ce170841b0ea21cc431982e106ba05a420d857109362ac44518b3086af1e3c28383cd169e1e246648c4719762e8c662873105c21a045a283570bd652dc65f865b15950d5e5a78789079a2e8c3c78cc50d02126c17087550eda1a6433688b506ad1a662b782e10d3219dc93188b586ba0e34419c18b12b11a665a286ab06fa180433c924d04e22b2cbf282b319861b0c45a879f2ed6327c2cb98108cb7111445786088c6733345a48ad10be61aac12e84450cb5141e1e687890fa62e42222c717106621e4301874903e60c9c04243cd9bfe1c849e187891bce2f4c3c48c450f122d3c6ff87910f1e11141c68c7706521c641688c6b0b261a643908755079a141c6478b31273632221e6c5b31bb60f3462e45078d725dac956945d006e09c40f286330a0e185a706cc731916126c625484b84da4862223c3290e621d2a222cdff0f221e242f5856f0e421e3c34c8b4f0b1231ac222826d23e6063490c82b1188a0baca438bd31926323c59883290e621a04223444598ee0baca4395772d120ec4622841b15622f4c6498c8f0d1e126c42584449bff1e246408de71bfe1e243c88c770f1e38345e98c45191e1a1c39883292cae246424d88cb03e621f4b9692989c1b1624961838f0a7537fe3c48c811bfe1e2470495071925382e997935a9c131e245e94dff8f122ac2451c6830ea2097435582b30d8622b49509805114537ee3c48c809bf3125c1d892d69bcf1e246494de38f12323a280c5010a412dbe20d8571290913c6a8584f0969f1e245038cd2900341fc18e8fb68fe3023c9f647a18d02126c3d042bb94e60d945b742278d5a1aa45a7420b84d6082a086c56b021a04aa008c2a501ba08f4a9682bb002220043f882269baf0214171822e9ba703fc4164dc58e5616443b94dc386ba537438682e9107d168e1b185a29b7f160c9e94db1ac7a04da684c17b1a1136ae2c88dab0eee1de4952945a9b5f06349044dad849e02126d5c59111d61ddc2c888eb282a36ac39b8bcc9b571e3c2c888eb28d236b46d58bf69b5b1644475946911ba15cc3bb8779110e1b7c323876117ed36ae2c888eb110d36a69a895df2e89369e20d932b0aea49c26d0c4230d3e16242304d9f8142031a6c1c411099535d63a893da9ac70314b6b93b89abb10941d74d5b8076010474d4d5988364e8a224c68b089134f63428d3c9a9b03cc1664d4b85a249d26a1c5a12459112601d8041083615d42244d3f85c2011c9c04d3d8e36181256bd32515ad34d6ae282f90fd21f1c4b94d27847a0c74692c2f32999007600e92fe9a37) (ReplayFast.packedGroup 6 0x438e7a782f905e6438a748c1790ac23a443884f3b835e3cea878c2e3062114fe04580870a7d43be8238e1f0f5143b67078fac9c7b59dc7ec4e319c7a06bc0d19052819f38c40679140a1d70244a6c50e58d3a55d2653c257194d0bee17d82cea10f568c4714ee1854a0aa477050818cbe19c4150506d851e0a5433c504f8cbe19c414f4ff58cc650026b3c65d2f4904fe6b3813e9efb19f438b952f30413dceb10961f03013dae4ea848e9e9f439489e82f71ed52df61b28a7896f72dfc5bd857316f90a5e7fa916b063e446a148c29705212a5656d836315291b3e3678f4d1e9e0bc47a84f5f9ebe3dcc7be82f722013d7e7b982f305e23d7a7b9d0f31ee60be48b64eb9805e3ae2736c2c30735393601e804100763932665c40f1995374e6e98e6c9fcb06b40d58f20827f04fc79e81431e9d3e7e7cf81a703463f927cfd051035a3e7a818c239046a411a718c0cf1c6140060a0814d20013ffe35e85f90c7636526e9c0e31ba539b66e980e701be39b27fcd08d212e071c7db4fd980625b0a7ebcfd7034606a48184fd79f6206bc8364fa1a2c606bc7f54ef59dea3f240e190bc9e8f3d1c8bb900f063a44b27a3cf471ff20c647ec4f4786360c7c88f4f4586360c7c8904de586360c7c84046cd9bca1b3279fd6bd209e4f7275cc03303012e7e3328b9e9d2b04644db488d83122232749c1b9206d38160278e049d0f06cc75848f79d8223dc8074e27808203947134e1f809e387a255c0e309551b363668e931d96070c7ce4e4986323ed2721cd5509552236367888c9c7b3e7c0d48ff09c6f068c0d681af20c9361e7ff81a91f41259607189649acf051c6c34d5581ce359a3dac2571aa9033e12082451c6e43ea059c04d012e00ec3d480cf0f6a0acc0594e319c6e38c2055c0ab007138de11c958f208d38c612190ec9c4f0fec9914d6b848a0fce1798d6a819f033c1f94e1f80a601447eb4e0580a2013475a46cf8d9e0bcc17b9072911b22347a782f11e99380678981ad1d7137f66fe905103863e7a6fec1bd036e3f92056c0ad092137d601e95c89bdf3eac0d69060816f0fec05b413f8292051c09f8fb8994f01546534debac3e031a3dec23f20fd033e3de80ce9bcb3a4c74a81b1035a3ac26efc20f06720c2a6eac24f04aa0c2a6e9cdd301ba03947434dd39cca038484846c78d8e3b8c06a8e649b9b37346ea8dd29b6b36d47764dd581c2036c71e4dd39cda03547764dcd81ba039406b8e489b6b23dc85a4d8b835606bc7884d87829a050479f44aba91e12ac7854d7d9afa5cd48b24d7d8b9217148b041238812048a6b7cee31f6e071484b46c781ba035c72146c588261502323c6c70c8e1b124bec67f0e2a25f2091c0f50245247633f86831239152e2a584ca8f4f0c743d34b93828e2e4a6b5c14924920cda6b3c0d91dd9355632194250125353e1fb91cc8803016c20080929a8f06ac7d44d399a72171c2e491da9a73475c2e291d29a6313bc6244bbd80b22ef2694c27d0171344606c80df1c7933f63ca8541071a58f2665c5b10a81004613f801098ff06cc0d59030977b292c01c81e506252e660d981ab1e8d2e4e0a5813f1f852bd60a0814f1e8929760d68ec88cc306ac0d890168247587c21e4073828e048c933807280db051c036452381ea132a284c515027510164a7813482ab1a54a91411b82aa046c20285c10a4634a40c581a91acd101608d8155210e16d47138d310b9238c420295d08237055484385b50236142471385c92b6638c2284c5b50b7e1704ad98e1e8237055408d8ddf0b82375208dc50914ba14240aa8e270b92171c7188e3702361c24187866127f2353a330cdf505e6051c33a86611ba606ac0d187c91a2235bc40c920f031a373414f8cfd04fe54cc922450982aa421c3ab875b15ea389c2e48e310a12353c0d683871c092bd62df85c11c3e14240d78d468cd32e4c5cc415582aa364c6c385b91b1e362c84387590eae19d433986690cc21d542cc859315c22ef466584910a1234e40dd8d55241e06346be829f06ca2b2a416c1590a81148e2e085bb1c4505560aa87590eae16d464b81551bfa16d463f8af50a4638c421a85c31c6e061c0c881931ade34c467e8deb0202038404c80b50f6a1f1441683971bbd31fe63f87590ce619843aa96531c6d31fe3ac86730cc21d542c5819308c92bd60b1964494bb1d642da8757192d148e3ac87550b6a4c742c58e370b7a38b20aac3910ce619a424880eb09160f9438386fd0a4637f42da8af502aa16f45de8d6b0a3a058c0498a5d0eae1d543ca4a5d81d61d5c38486750cd219843ad875505921b749ea83970c72021414d956b12963794330867505361d5c3ad8a5d18fd2ef63ac87570eb643aa0aacaf50ce619a424880eb09160f943ab86610eb61d542da8e051bde0e5c6ef83990f2a1b745de831b0632353c6da8155172937be7028373072e38143ac87570eb61d546fa83411ade02940c0894f2e052bd62cc8e0506f638141c183810eb62bd26b5c5091c0201fc6b583411bdd43ae2c98c209bfb43ac1c88dfca1d7389c0e381c11a8e01fc6b350c18ce619a424850bf8eae1d642d950998cbe19bc2324d8b9b2616f46c550878cd219cc245507182fa0c0c388504f85265af2823d047209e08f4892504fa282411e11f8245223140ae17982f921e1407e0a69524a03b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x473e472879d26ee2de28cec175085a49ac1358567147e43ec15a4cdd858e2ec61c3839a869b2c441a68b0a96d32c4452fc37b15c60d9c52f4b4da36a46c42e490b896230dec5884b4b8e2a3372588c38316212c2e3bb94690e6a32d21a6c8e711ca21e4900834c94cf15dc5338b6906ce2a22533c36306ca29b21a6ca670dca0d345ba8719185d299e5338b0b182e1e646174b0b85a60d32533cb970f322ec21a6d28714ce0d32580cb4d16022c2c0838b4aa2d71caca7c8748820b30bc5ac810517ed433e8b5931c901b2034867519ba3364672264c4c9239d499e85d91b70b8a46ea839c27d20e54926045808f025627f2923d21d08f646c2922cc5d0a4e324a91ed0b70b8642d28eac5c70b8a46dc8d7924508f60684b158f849cfb48043ce8e7ca39f468c85585bf234d46768d190ab0b924672867d0cf23aa16fc2e091cea19f435486d85bd219d2036933880c8993491c91e44c38992130c04952458d9249228cdd2450b8a171c8cd525784d600e28ead1d50b9247627c2c5c51f09203692b880d21ad49ae3ac92c4a4cf16dc2dd85b92199495e2e285c723a149363698d9ea4931b4407a8d9ea48f16dc2dd90a8a48b42a42e190a6a47b42b42e291a49e43171c79081ab201d444e90e9113217148e677981c31f8d3ae63648eb8a46f1a5c95a5231820e323a826c5c10b8e46ea74ecc8d0aee30fa586c37b1619390674e82a50552390274ece9d1c8d3b3682682a505523b32826ced3054e4132916c2f704fa29b28b5c0010762031487f4eb98da219e2055ceb91fb2043c0554b17a2d62c5c2b98b1ca43f104c20786dca43b48740d681ab1e49487680981b11d89409681281ad2365486e35a84949d17038c06e8e8aa42f057cbab4f4f88163d3a905c00107ea386a45ec3771179481e39587192c660ca4a0b51fd8e322e3a8f8c20f012540ee02a805b09193efe79b81a520d50b9617182e504ea20fa7d3c71d17093d4e35a96f69dd74a1496f4e5d8d2a5d6226bc4d710fd01761bb805c975f2ebc579934716cd2c361c18b0c985b2ff45b58e5d180d2d5e616837716ad12862508d949dab19f4a944ebf9f7a42cc85888f51ea53ade33f92c89d0f06fc7744b1386e60dfc5894dfd9bfa3ada5bbd2050b151f363e68eeb1f7e06dc81d47cd8f9a3b540d58fa68f9b06940d18ebe8db31f3436c8b77035e3a1a8f0c4232ce9421e34d94b49f031c549d84ee796a64c72003c0e1000d37066e08ee69c134fd47c04d2981be34a23e6c1690f992cfe7048b3e8cb715cc32d4daf9b5e4812746d087053135560718d549a1f10ac7464af5828e2bd2212c4252f4125364a68d0e9a37015468d49638856258a8edc6ab29f5475e10a9684948f1a04a5f411d807a047234ec69d148d09e62c98278801b1c7400641158e3204528e0c6a7290133ce3a08cf2961f1a8c5874a538cee294a831d01320c606ec8dd4eb79e123adc0dc8ece9f5b5ac48e08faca39b0e7cb5881b5035e404a48fd767123e3adc0d68ee2a38f0e0c1bd8b12a38306bc0d98ec4873f0e7c86d4edb835206cc76d4ef588f61f3a52ecef50cc229728cbd1592d9642328cacb25165e15cc59149039206279a8bec69f0a9545de639826518ed458e734827d20e913b6a7681eb09d93f6e18d83191fb53a761538e7e8f5b03fc3d64e99818a4c72735c3f724d52b46a858602897b12f46ff8ad0999b39ac8ea8ea3087e471a65bc999196e30c41b88bf8996f26645ad4c99993232dca868ccc97c3041c5f04e0da50629de9468a76912b383444a4e6b9cd63a6421d8e9c9cd7110422191c09c1b39ac7064f2f9e5e039407191629e5f425c07390d081af039406b8f2ea2eb038c06b8f109f5b3cdc86d81ab20593e06a8b823705c602127bac24f1f593d867c08f7505e23d828a8c6a919764116a7a86c29f8b19f43418aa69f5b18cc10f4e619cc245440d481af1f5939868208fc50376436a728ce611ca206ec7394fd7806a0f2a6c5c1d90a4131fe63f96d89adf3f5c8224d119b1635ba363cd110d8d362e6c596a71fe138c671896b89e9f103c2354e6b888210ec7354ed79dae3d3a722ce450cf145b61c293d0a2d715dc2b88b42a2c32d1c59e8575163143ee2b0968ca1c759c42724f8da23e06827b4c3a709c93d6e0f5822e9daf438c7b482f11eb51f3e3e796969d835aac6824d1181c63442721c6a3053d383e32e982c895712ac7214d479c1e3b040d28d469d833b5c0d18ec085f70bec7d48ed70386417a17dcf8d05f63b027c6c1bd036e403a514d17d232a0bcc7c647b581e61ed24e8d0ed13a215c451450ed939228cc2ba8a1a928b133c4a2503d881e132a708ce11207a06940d18eb6a07b3b8c0db8fb69c1f3f0477681b72079249e8768e0f124e4d3217dc1b91e410b3e17d82cf21f6455a8a8d06b034640b28a0c1ad03623aea89ac5812749349e07f8d26815b560c056512d9f8a070c7785125a16a3f040dc903ca24342340dc90329e7710b4211858a98ff31fc79d8ec8813f027c06340238cca008a748cb530ac63a4288fc55d0b15447688081952131446e80b9135063a45f288cd14f211606bc7f1511385523bc2880c65f0cde118287fc65f0cde11a2319c30f0c660c2a87dc2ab22293a56386870b1d2943d6525830ea1e71e3429050459f92437c0dd904497b31cbc398872d17b1) (ReplayFast.packedGroup 6 0x2f3464781071811089e90c81db296e09ac32741eb9a72434c86e85c321b1079666e839a800704140f2800324261e52001c1e5020a000c23d887a8007000c1ca81e5020a21ec0f581a1000603e40ba81e5020a11e425782270ac213c43ac869d1c2604aa2b0c2e302520214127809289e312bc01b81a102ea0f2c09597931c25089e0828a4303ca000c0f584730ac228fc2128f870762089a1baca4917a50c0690e85c50c49089e23c8473092e528c158838f0f2a5d6c379862913f60684b158301044e49149c24227996e327c1138b1317ea0d2665f8b0086030d249228301216d0d262c68c2d11d2239c43e88790c8e322c7b28bcc83d7000c0bc817503ca290c08287592b3a06247c3803721ea21ec22c8189018a56741588435092e163423c84730f7e079c0f58e831c2618543168137071e0d2402f8b0d1f8a45421a4cebf06033e14923400383ca041443d81e506ea109c082800308d21a7c3ca400388e611e42c681e5096a12bc1ba8301084e125c082875908a219e40d081750692290c1cd925107360dbc1d881a12c5605a43ca85eb13f65d6cb0086f30e26254caf9862f0c7e13c492294cf0e9e40bc47388e52402000c4cd8c07169e30245ff8c0b0d4e13a2001d0470d8e000c52f44f189e22a4c5338aad17b22332533ca671d120a0c8744a93a2de44a418e900694cf09fc13d8e7a919b2a9c4949231152513c65e68fc5119a2fc45f686a709e123365ec8929154e2edc5f797ab16c50dd60f2810506ea21eebe98794890f3e5c81491c311ea472a1bac1e5020a0624ace830102f210d424b8a430eb2163423c8473095e3e1c3df92cf03d6121c0468bb1064e4d041c687950bd65d6c32287130c5a0dd492290cb0706299c75f448781860624ace8175026e10d424b8a4317620c9c1c684870f2a18b4bad871306ea49148658383059e3e1475f437586ea32dc5ec874b119a1e7c2e88625835a06c47614375a2aa442469a827b231d0c060ba92c12f26031443d826b081206840ed84b50c9e04a48f841e5820a10b43f881e5033606742b4810d0a4603d423d8091033a066c0828301018e00bcb15837505ca1e542f58218860352dc3ca41e5af0a079211ad0d7035a40a20f2c1050fe205d418094d71c960e540488f8715c610b43ac826b0c4a07946eb812b03420a5433c86b904691896135842d0eb259bc09581a105260a540f886790e1e11e42b2430199ba04143f88175026e10b4521839b161641ec8ce8795034217aca4f830129be5cdc32e86651f0e07c48898625092a4b2c89791b9036a5aca312d49f073619940ba919d0342537c18085eb2e6e3e1c0f88e0902fa290c3ac858d08e63a44312912ea2274914a6790cb123e0e0c8898f8522c544be2f591b9116a32dc8978b5707ce247a897cc9f162648545e54f87885a159c51f856105692c2e66e839b020a1fc40ba8137085a290c7c3959d0a46104489784030ace159424a86f90cba1ae48a293d32b1a4efc18a8b0b239a16648d74b11962216fc2db90b8962346d42dd90b69617499c58591af17a60c7e816831f22712c2e5888b0d0cfe2c2a897c10502ea33741cd8f872b3a10b43ac856108f211cc1d78a3f04d619e435087949f0f0684a6f81da9617089c65d8b110ee63ce45854d35a02244bc8c78f871a6a44228eac5990b2e31728e7c1050f2946beb2e8c94a33b03d404f50fb82863f0a865cb2d0a4e2c8283dc7f1249204ac29181a0a05f32ec3bb4f398e361c745c34cdd94860e1a616c2270ef12c2e47291cf0f3a53dc9bb8bfc95831fc4c008ac106792b8e6ed94d694cf17149234a5fa1ba3ce44f1c1ab205d153684f82f120f5000e2e290cb00063f22082ca43020907be967827503de0212276c40908060eba082c1050a9a534c34a971f0186203421484270eb236ec35a869508c2577c050827512764ecc23f924f2b0e18c427686f328d915362598104840b0814042415b86ca0d9c5b54105820a06740ad819a8a0f1a342a642e5810a544438785070ad5028633c80a1259d056e0ad962b1b020b941bac38d0d990d365a691af0b8e42da172c7590d6a056c5d882cb2499056e35a842d0d2e278a082c759020a056c8cd834d14be0b949a0838d14ce0dd4922965d21aa06b4813437586ea0d941c08bb485cb04140ad880d069a158c0bc87590d6a0b9252fc78f0eb2297c1c68c951622299e406858d169a475491e4a5f8d6a20342b181790eb20b965d886d30cf20b949678084869b056c406858d233604143c7894b15c60e341a68a6714be2d32571c10502b62c2c8cd8a670f1e252c5d8838f169a0dec571836711692c2e082815b23361e3c4a5880d0b1a0d360b4834c82b704140ba815b097212fc4fe834982ba497c19c812a82b70e1cab7410582ea05a43c787590d2e0b1c66e83272682056c406919b071a163487d8563246e1ad413586dd147e30b4b23848507d6101cb0a93df020a0c345d5834924461ab48b595e08497030407d415b99ba1e3c9a0832702d249ac35a84b9097e46741359395079e591c2b3858d070e1b54a198105049618b40ad8349a48a597490e90d48497092c7ad415ba38e0d22082cc9516222c2c08288e723fa1cac43c815b0e9530b616386970d6a1b7424783af2bbe4c144594bab980e0d8c5c4434997560d246164bab861a473ca3492df1755)) (q (ReplayFast.packedGroup 6 0x42dc177903f037a3bba567d4dd069e09cc08c803895273b6483081c31f552a460de88308a2709fc28985de853b040414e49538796421c9dd488d836206f4820488b88a22d8a418cf2720ca06dc80a47ada0d640b40dc90628d3b46dc81481b920d118fe31f89fe8cd32c448b4464f81be0364723463f8aee270a312c14502963d0a110c625044118a679981a520d10a76179829c8ac7115c08d94e28ac315840d392ae8ac341940d88edc88a3114471b8faf036a3e922a6cd672465148e332866d0db912260dd81c11f79121e2938c4088fb11f40d381a3201d11f682f81ad1f5111460d381a320290d4624480ed0da6478a1a4c4ed29a90cbea0e8dee85df0bbc83081a51e450bbe0d381b11db104fe5cc8eae800704fc0018d1905de1bdc32f876f192e16cc6f98e35219e300ca77836518e90bbe001813f192e16cc71a8d910b8a38ba09fcb530007000c23e8349090e000c1978c73027e010c395874f14861e3c2f5816918be31c4628940b18da133c9ae85f30e2e114441888e706a2525c4a4888b262a0bbc5c2432f827e0cbc5218c96865f0d24197848783360674b1595df0db10cbe09f8a430692000c243813f065e06243ca8a432e8a4c72264cf27202a06ac85d432f8692000c29184c9234a42b47c1832f233e314495c900b1b8213bc23b9198865f053c07283ff00da0744b0887dd0fbe1f0c989806b0a6a402c197934122e5148e09f8a430692000c4ac9341232a31dc6288bc9070604c41c69014899304fc52184c9000653bc63a8367170913260d0813f14863a6225ed713192d121e8ec8c7318ee31d45f693c918a111f663b85a118a1114638b86a926ba525c474832710fa54641cd444ba43a44b4ba04349827e290c2d94301a146400c0d19058851f1b4c1cd422388a2088a113d0012645087e113821f06ce2a42113cba516e20d9453a421f959e0d84612413fa2ee000e2b18629027e000c0ce819b101a1e3c10f830113f649b4730421f83361a8464f8e60800704fc314856300060674570819b101a1e3c10f838f0692089c18089fb24da2d5a113c19b0eaa1a841478c9f2c161b3210fc19b101a1e3c26485eb1622089c18089fb24da087c0958033043a112c238d06921ae068c814421f9622023c0468645043e4774225c5c5299e09ec83e4301889603d43f885231b02031c2018495005a1974a4f812a844f066c406878f018a4f4ca5b87f10a4604ac0488403006657cca6391452bbe125209fc6290ac6000c09f880d09921e3c2f581a102160c0434e8471090e21ec113827f097a533c8ec4471834220343c785eb08120f3c9e189530c8a1582180c1a102162034264878f0bd60c04243822708e211f2243c10b01f2121c09589fb296e2b8a243c08f22fa1fc223ec63f09921e3c2f58227162209fc55394cf15622ab490a8aaa88e316ec2db8dff1cde09fc84943018342042c40684c90bd610241e783cb13f64f0c01b812b12a6057432783010b7616dc2a68668860327ec0d0926d021611c41c7920f060111c631f812b02ba13242f58b1104fe089ca678219221e46141788a6e827f18a440685630f1e13242f58003031204fc1ca94a317de0c2c23890dd2312477c2df866905e24432238c395071e2034ace875525722034a518189152611dc23e8471185a10d45858487111a19a209fc629027e203407a92b9272a3eb209fc629101a158c001813f161a11dc9a08189101a1e3cace85eb176210d44fd80c5090e557c5a787ad193219a40fd8dfe961b0e349a08a92827f0624406878f2b3a03d495c939515c204fc5888b0d0016036465b90d71f8e42848618f59048a0ff49f44cb78b8a06ac8144c9fa93e49b2616c0f320da027a5f7c2931ee92f660a28bd897db10646334bd982a23ee25dbc14d02823fea533ca67220633148a547ad9e9a41dc83c8fb317261eb25d8c0f5013e52dc56048cd859623325b4c25705992c4e5898f30969b363c5a68e2296af2d5c5b1d04303723f1a5abc1a70b8a41a25a7d0d71f8e432486184ef2c112d362e48e2c96273cb42e48ef09623459c2e29096961b3bcc2e28f329617121c86f4a9395c20c02243c5bb0b8a121a52fc27b14933bf47e781ab20f9233621186b502aa0b24200848e916b12cc3ca487ba2d245942df90948d3b3a8c74f85bf1ce118fe73985c51d410c061a483012471158e3ca80030ac616cc40645638966158a314c0030b65158e00185b30daa4c742b0cae123bd0d265889266860b102423441e59afa522484885c32125043666d94148007000c0cd819d239e484c0f28395071a04346c0962b0d9904360ae85eb296e0c14a63810c83cb000c8e792130bd606740cd8cdd073607946c096bd005e51ec172926d0d990796c1293d2820b022c9984003820a1e542f58105000607943ca838d069a20342c6919b148618a42b088b506ea32dc77b8b130d5223a434483488ac30c9ca5b8f0306e90796001817902ea466c521856129a607941c7834d0ac617ac34d8cf12e3e00dc0c490f516d2252a2b1c1e50ac2000c08294d30c7d158608285610ac518be38e8b908ac7000c0f281050f2a20342b181750eb218bca5b863f9bb618fa317c62f0256023c31fd4a103d518be0d08a9b052a0a3c33c86b90c7607aa314cb0d16ad0d361a68b4d0b86171485a45618bd61e52278cc8b095f) (q (ReplayFast.packedGroup 6 0x19c4386865f0dba1e543f783131af24b0405d858b1d2a552caa347ef801e197c68c8197071a19c4acd829b2bbe342a3d5cd891d82432a08ec13d001e1c340fe8d571a6e3614681830f2b56579466b811d170a1fbcaf3810112aa1eaa681c5f90bee18ec0078d190f160e340fe813d0e1a17f46cb82eb06262bac8bb82771bda1fbc68186b29b2f17e42fb8f312c29342e685821f169e1aca681d0191f9e354a5a7cb4f034e06c468147efab6a345a007c5e50bc2076400742bdab7203c2007c00f03160af2250d26d09410af64908621094108ee6cb823b1b31003e00785850afa0af45d48d950baa0e3c71d81b51c0d0c467e98e28857b04f46ab85b5000201041d886710e1a17dc32f85fd0dee34dc14f8921057a0c3c10e80cf0baa1e34af28d95264638ec300859f12bd0af64908d950baa1e341c68e3b0c0206d42cf87ef186d047638683112b320472007c5b50bee17e42fe8195001e34aca3d83952bca3654699809d00d9003e2c285d50b6a24843c9800f0533360414c400f832a09dc92a800f2bbe0af26bbd0191afd0af669b813d1aae000402082bd1a0e4c8a6afcd79061d342e6bd8d5f034a342a6b9c001008202749914d21800201047198d13009a49a215ecec1027a355c2fb8fff057a35da4e8d0ed13a24c842bb89c69513211402d805713ae279c31f87ca868310fc1a08a8899df1c341878d73193200041d88dbd1a4236746778de9245a3742694c0bd031a3a524b5c5990c0125a667f8d331b4a36dc694827f29925712391c5f70bf225d44b4872312d534760008041013a347c96a93111a39339e13d827f19cd3f6e2fe85fb0b1628fc0cb4fd99b023a3268fc147029a347a7e9c43f19fd36e6af28b849a8b579c0d1926d1a89352611f823d1b7135166a285c91a9104766c48d171aa6255408e4fcf834e579a7e1c27b1b493ece1c691f89c4738e42e28e329c3b19bc2fe85fb0b16447c7118a3e9b371bfc385870d0dee162c2d7856c99cb02746bb80df19c9361688f818d1931359600095d52bb63592382d5ed19c90c6638286f7063216ca6bcc0010762197c2fe825115b134de04e8d8501ce35da1fac3f5000103c600080410f4a4c8c9868d851aa603c46724cd79a6e59cc1208d9a828b335c0a24c2b9af230ac6c44d5780020fec1fe8e1c827b04f46ab4fab84a602126bcc151029e35e269bd6731b7105166c481451a6d34ee028804f1a75365e120823d1b2d0a4603e80770995028614880a08f7b09143de4fa98a42000a7cfcc7318ee31d4a058b4a8a0b199c32f85049f3b01f403d91e88a2f456c2778fea8a1f145c28788369f0f0b242614f85a7ee2f3274cc3ff1d313d360f18c0c84eb4b3c8788274857f091415f9319066120b60a68f4c8a0b14144164f8387f64c427bfc75924813dd69e983912c313dc6242851e9ebb359c0ed8ff524fa086a7a6c14302a23f0a7a2cf9f22423eda416d21f10593cb682a81a31ff53a4eb2b8a8286030c047968e931f753cf684d831d21051986794866121793cc6047809106793cb60d681a71f453c8ea338c709e0709347ad4e178f0a0e6a1fac3f507fa385a77fcf17200606dc82c4d4f87fe353a5dbcbd9176e43ec84f4efd8daa11ccbfc4ef78bf21d64216947293e743acb2d48e383b6496c14f43198a2a238c0ab42a9855227ca14bc319052e400c18e91269d833b046bb4319852e0c6c18c8fd29db33d147ed8ffc97e314745f8870f14490efe3958737077d3afe387851e85530a941544e4ba24e450c1538f169c6b05440a28fe09727524c7258e3495eb2bd45c94ea385d2046265fc039143a5c025f8c6f30df214721dfc73317e1081e9de8039040e0efa4f0c9e113ca39825c9cb93197e051479e4e9f894e0ffc74f4bd9829e2f62750c40f05453a7e1fd91c49d330fe41fe91be9c9339247dc4e919cce41cc8454e7ba0563d741788f7085530aa477f42f785ee45ba722c0291c8939c612982169cdf44ac8c882ab1e3539861ff92688a670ffc2994e4b8b7e16f485342f79efe0bdc8814e4584da1a846b38ff50cf127ceabc8f0680931a8c02449efaa4e094c34d8e448ff3163c24d87f8857b27cc4f782bc9c6b467c2e490ac9c5f149ca3c44478e32111a716c74f0d62097495347fd8e561c543fe43e787ce2ac2653cca709212b4633e8ad09c47015402d921a9bff17d43578d749be732d41948bde9bdf05a46d34d8f8e2a5f7a6becc67020e2f1a69cc7150e8d32f638a8c0a97c32f8465e41e383c6324269ac72b2b21135626a8c5890b748a442d86089a0b5bf418b84e899bb216c35f4cc58cfe1c5435491a12ab2236c46c889d10f222dc275874683e309c417381f097e745ec80a831d2265222e15482ab222d21ee81b81bb1f7511464458451217519a62449039038e3e722dbc87b0b6e19a204bc09717e532fe57a8b931ead32de01e93e112e1327e0be957e993300041d89098947328e42b54c2d9e722b4a5f7c251042d2fb638696ef06252ec6243857716e3316c2938c90890f121c61a4b639816149c5ff447d88fa44925abcbfd0aee30325a7cd53162306f46824b0d9702149c5c64b0b865e40fc85b81b91f852b864ac8fd921e92a4e5498ae1202206dc7914ae1837206f47614a91952220c40dc8ec68c73037c12285128c6f18e431b809283cf079ca5942ef85de) (ReplayFast.packedGroup 6 0x197c0c6856d02c65794338865f05361c3418780010762570c6e78df71b4a042413d88f881e3028c029800f0dfe1c2c338870d0dee06342b680f102320c62078c70d0dee1c2c02986ff031a15b4051800f0cce197c07881638dba115c3c7858a81e319c432f829b00a6199c33780f12b9e115c2018d81092903c6338865f0536014c37f800f0cce0e343c387950b120a62051c053001e15bc2fb85f90c7607f468c80f10f1e1c342fe85f70ce2197c14f8aeb062617e431d86bd000201040518cef2bca335c10f878b073625ac300836f1b22372c712886d0e46347c1fd95ae81e3014c00786ff0e1619c438685f70bfa1bdc0c6856d01e22bac08cc0292582162a078c5f90bee18ec3c7870d0626014c0fe80a32bca1c3437b870b00a61bfc0c6856d001e162c5c28d292f9e56da051c5f70bf2585420395c080a7014c1cc8053014608cc1c78d951c0e11ec0d88d128147014c1cc8053001e1c342fb85f9023200a4b778d2b01460214078818b094103c600083b115be03c46ca8df71c5237846d28d3319fe027468f8243087e0a0c00492108233014c00780010762028c5d48119032a062c88e81632ba65bbc094894f058a162c4fb8001076216ac24285210829058e00083b1001e014c68c80a3023244740c581951752058c5bb852082c742046ca870d010a37dc6a2821e82332ea43d580f1871e063407896c10e161c3408c822d0f9d04266fb8d951bc236946998d71013a347c1218cb681e303c43598fcf1b2903c63868aef061e36e2051c39500a500760b2801c80a7003c0518053032a062c2c48583032203c40b1847b13ee04243e741639a3200a437f870b0bee17f408e8789028a086410e8091011a049c4fb85b3090a4ed20a2c70d010a128208ec0012b7e373c6fb8ce7071a381c7148cff068235c2078c0cf00a7028c0c880a3001e00041d886670cde197c0c580530bde1484ae8911d243e162cbbc879480a7028c0ca8ce50ce2197c14f818b1a32003c2b785f70bfa0474078847307ea051461589690d7a014c10e812708f627da029c0010082373c66b8df719ce4c440298e1a828b15bc00780a3032a34640c5811d01e211cc1fa8ce500020104adf8c331b2a373c6768df719ce051435e82c126221ffc0a7930d1ad2177c67b414588e630cc1fa818b032a003c3ca8785028a10d40b1921104cd05160c5800f1b3503c6333865f0dba25a432f86670dba19c414f95bf02ba373c6fb8ced19ce1e543c2823b01e205140848db0847717e4028890f1236242c4c08914823b17dc2fc863b0daa19c432f8195053e17f42fb8aeb0bf218ec0c5856f0e1a0474615808519ae03c4028839b0f160dbc30088bf0e46301c48596f9146d04762fc85f70cbe19c40ca829f0bfa2bac0c59615080e30cc08e80f102c718840a2411d8bfa17dc575861d047503c66ab8ce5000201043d280f1261a37b438297111ac9028e007870d0bee17f4051811d00520a8c0b18193281a52f41cb82191bee373c18795e519ce29ba151c11d0f1e003c051811d005221942c492531fb2065c9ca8e8c823b028c00786670cbe047468c8505243e0a8a297c149196d1416338865f03260a7c0b181cf0a4a16342b7870d0bee17e431d83190626373c6fb821f19ce17343ca8397110a332caf2887d193229ec53687a114f10c6638685f70bfa357c10e411d8146003c18c85050cbe199c08e86dd00020ec429793991fb514be0c68ef48633028c08e800f12d214bc00780a30f2a25a40b28ccb06321eae6c281968633028c00783190ce2197c14d80a3001e5b046948fd88a5f35e482780bb031a5b0474a4319881e535208ec00f0146031e209940d23d1028e2c6800f0ce21c342fb865f0bfa3464051818703260a7c0638397061e0874af28b85019e373c6fb83911c6634cc6d28d71171a381c297827b2031031e338865f053e073c2b7870d0bee17e42fe8397061e0874af28b85018e37dc1c8811d092e173c440887f0f3a479c18c878b0c024b7c6038b7d17590c662fb8c2d171d04765c280010762199c337865f0dba11943ca858b2a962c3471940c78bfa19c432f829f0bee1c34187821d2bca07f46778b8f02b629ba051c0010e1a17dc2fc85fd027a031c01480a3061e0874af28cd70f1e18ec6ca809d1c6634cc1fe89551be9028e06385890052003c38680cf1af20c4c051878f1581028e0638029019e160c2c4813d001e1bfc3858d570f120e346ca80a30b66047468d8f70823b35e469b8d57000201042fc85fd063255f41188d3b2b7a4c8a051cd790bf217f40cb8d812afa08c468380a2819f17dc2fc8d14818f003c00083b10fde25a4063818d27323872063c65f0cce047400787ef12d21b740cb845701ea162c0678d81018e00b43e78daf0275033e2c6800f0fde25a40cb865f0cce047436e84570b161e2c2b7839b06de3e7c23983f50d7a00041d886f70e1a0c3c06785f704ee49e405d8315136e336407e847b0b5634743d549699c2e1e523f7c11d001e19c432f85f90bfa1fbc0c6911f053e10d46bc8dcf1bee55f44b447ef823a04f40cb838d0fde11cc22b83f518662c446bc959b04ee0bac92a847b2b76028c6bd8d171aee354a588c6710cbe0a6c6c082310146354c5888d7e814704f40008041013a1e945a787c31a46028c6b047ef801e04740cb838d0cce)))) (q (q (ReplayFast.packedGroup 6 0x3b2a084c0f10ac2410c0de8ef281e303c40848e87207104260d481b31da503c62b090ba819f15c43fc40c98a4a16da063c1691521028e51c88d4801f0b44007409d822224da04cc1a90911025616b892480a71c548fe4041851a079a014c575250a4b1c36f841b0dce52442a8402182ca33f2007c37f064100263ad8dc2800f2c5c8b040058d1a1dd2000c00700fa01e401085430012197c37b876f000e03c40048021000a00041d88a89120643fc0c292dc800f00244d48009000e00a40078b530042001486794ef0732373c6fb83191f8500a60048b53000e0084002800107622022007c0091352001c0048b530042001400083b10e1a17dc2fe931d219e440487f8aeb2dea24acaf28b85171e15cc5c140078042001c063800e800f00a40048e39001238ac00280010bee17e431d86bd000e060c0c78d6d19f202640298e21087e0384b2187bb10ae0102029c0091be217e42fb863b0d7a08cca4a8dc90472037c2894007801238ac00085f70cbe17e4696814b00a633e40fe8d2b1c42372421f800718760324120949f28ae310a029c0091a5a17e42fb863b000a06146b68df11a5637241cb83910f163764701860107020a72020c00107fa12a2014c00900020ec40aa805280430764002c0051f3a36540028f9d00ae354402a81ab1a250016014800900020ec400280212202103cae88041281a5a446ca40418012008400083b1000a4404207843500520004a0685432d2205646998d51035e23d471d95a31c3500860108005005200242908865281a5a446ca80411c5240f4904878f26390106000843b0b8e30e2010c009000a00a4a0696911c71001600280090052000402085f70cbe17e471c8d951c66027471183fd029e31b44f28b5318be025463a931d219e15d4a7780a324d200842ce84e71c3611fc71d40a38bee17f411c81f70432369204ac009135100160048001076217dc2fc863b02aa07f40048029000a033c773400580520024acf8c391aae17e42fb85fb1b1a38ac710809d029e033c0029605080e4b2c27396f12c2a36cc6a489e0800b00240008d8d1c56053c70c80050a62218c4208200800b00a4639800918ea00042fb8c6d076a3634715814f1c32001421f8cf90e2e1f2c09092dd26e2317a014c0a3012a00a4333805b0cde01542eb849481e33e7400740a3a61202563c880950bd2025449080a32b4617b46ca8e3b035e3542051d5c10bb202563c985b500021bfc38585f70bf218ec04a80f10bb6028c099847709ce14740a984b71b2a38cc11c809d07fa053c69040a381e2176c029800900020ec432f95150bf217dc31d80a281e3014c2fc85f70c7600242da800107624404aec80f107a23654714809d0876310c61d8c3d187e270462087150e5a1a9c30d8899113a22244659679203e5bf2078c0530bf217dc31d85b500020ec4aec8d951c52386c04e843b073a0ee441c88511d3d02562fc85f70c7616d4000813d00a6365471980950bb638ec0788e1b01460e742758435107903c623b81b31a25028e71d866f0e1600242b28e330dfe146470d84eb186a313c2ba8c5a812b17e42fb863b0012014c6998d95013a16d400083b1220217c4714858d0876310c61d8c41187e16a408a806c80a717e42fb863b001f38e4004c00900f201f40078543001200a67ce805b00ae21140b089d680131bfc385870d0bee17e437b800f00a6002404a8195031606442b680a300521624b778d2b1c76365407883950bde02143c4926d0a3a325a078ce3b01e2170471440f180020c4461c40a380a61bfc04a800f0cce028c00481950211028e36d80a2812b00240c8809500520024029800f01e216240ca818b1a3204742f7878f023200042fb8c7118722a944f28c6d1b9e365471982b9076e053c6b9411d99ca00041d885f70cbe17f4aec811d028a2b6492c8239281a56dc61582bc823357ac6ca40f1819e0256004819101e20024029800f000201041d886ff0e1619c438685f70cbe17f42fd86f719ca062c14f856d021217bc08c81632b7e2b6410e9259185608e4093858b007227dc21a809508ee482c66c87a51c761ea498687df016a36540e885bf19ed058e338865f053e36546e78df719ce57ac552411981e207f4084c70d0dee1c2c02986ff0012062c2b6800f1932162a078c195001303c41cc800881e3002438680f10052064c08483191b9e0c4c6fb8ce7072e57945374109819e03c60048053001e1bfc38586710e1a197c37b80f1053e042418c8dcf062637dc6738e3b1a32061c10f856d072e57942c98a72821319c432f80f1053e0024029800f0e1a17dc2fc85fd0c762bac18981fd072e32646778d19043e1e2c30085991a5e372c6d18ddd19f6058c91640f183260026029800f0012046407880292dde2fb41ca95e5170a1e2411640f181e2003c029800902321bfc333819702122bbc6ca8d1f27ce365400083b10f2a483c36d968104622b7c6838d73045b25ac71d41638002389421f8cfa8233199c337823317665bc2078c053001206340784109872a0022078cba91c760c1c6ca40a3a7ce1e52004c6710cbe028c078829f19ca0c646ca8dcf1bee339c6d28d3319fe32ac1208009028e1ee470a40f18146014c00786ff0e1619c438686f701e20c64014818d258215b42c540f181461bdc078870d00a6003c37f86670e16) (ReplayFast.packedGroup 6 0x532a183cd3f1f95082e04a8c03164a0e0c358940b13ce31d41838c71077a15bc5218c5f263a167c3bc88e9265e21f43768aa504da031496088a5056207cca8b86c3092e4ee4a68846b13e2294c58783b104163e9c3028c6c8ddb0c1c6388b2507061ac44f3809518060ef42b78a4318be167c3bc86b391d213de43e8608877b0c1c6388c75179233ac38a8c72860f31d404a8c03164a0e0ca0589e7060e15bc1de858b02f6338c2c684f6877b02546018b250706502c4f38a4118be167c27b430798ea2c941c186b10ee20254601940b13ce290c359931d2fb62a941de8367170a05f417083068d67279c04a8c031486317c2cf8b250706502c27bcb4b18e50c1e4f380951806290c3ad8da90b660c1c21184b32e8a577c19243bd98e61cac7c042e5812a300c3c48c750f16045c6384095867e45dc04a8c510dda1cfc37b8aa518e62f243598c7109ee2e14a05878918ea1c5459286f5112e31bc41092ef0d6e475c8ed88df05621d843af94c70ade0ef498e4095812a098c59240958f1231d45e48c730dee2a94398837305ae13dc5c289e70d760b9404a88c702d2317c2d78a572e2615e4144856f099a24f463642e58f1231d45e4940b18e61c5437b8aa509ee2e14098873106e60b5c3598c7113ce208440f92ef262e237c1918761064e15bc59286f518de1cf48ed91d705625afc3af82e526391bde6398bc92816097c3c48c750e2a5d2237acbc906e60b5c98788110dda04c462846ed89ee2e140b4816f129a317a36fd4b70d425602359d4c50ee20cfc8bb44f789ee0b4ca0586b318ea1e243c78c7718e631c41bd87192f56564c55288e911ca1a8499792012a9a31b44bf945f0c06096c17883448d67502cbc58b2489ef0b4c175940b18be05bc27b8c751f4e0d8c9d48373179113de19f878922ed045e0f08c730e2a1aec5e48c5109ee317c2ce93711872115c552811718de216c59244f798e60e142d792f9100a15bc0fb8c6e822f2f2462881310e7a0e14a0984f706ce2e14a1683fd022e438a27bd00306fa2c921dcc12f07431e24622412f986a2efc620812f073b1e3c61f412f825e149c359412f8e6a04bc1ce8c390b2a4b1c473885f187655344c28c36873b161c2f58c3a825f1aa439a89290cfa3df490a98210b2a232c461887d10aa136436083fb01ce09042538853107648ac1dc812f07420e7427b46b38f2230e233cc72b1292564a329c59906f60d8c32985a311a6239440e42798ae609e2338c19d0336577c31089268cdf17cc4504669a54a1e7c43095a9288617322fcc2e30bf1199ea8b8dd68cbf1a343b1463da04a434230ec4b10cca1614b6295150186561c49d461b84de495a156cee10559114638a939282135af40cb409988a2042404c45fd93aa0b6c01c45fb8f2608e20b1c38302c5056e0ad8a8b06c629ba2fcc209010917de5df810717f901766008b2300ba2e0a2f7c3ef18524bdc2468663010e0c4211cc78d0afa161c11c8c69047215f463285ef047215f42b7834719d62f1a2f7c2390afa31aa11cc5870b0a15bc11c85ef0bee3034621837b0b3e5d740b7841b0dce1f8a2fbc5fd0b3e00a49428c0919160deca3445ef847217542be85850b0e15bc2fd8c8d18861aa420d93a30bee106c2cf8c8d0d021aa4648872b26ba23a447388e5262e4a849ab85550dd605a46ba825b165e17e45e8835d070617bc3818601025a2fc22fdc2390b0a15bc2fd8c3f1882167c3fe42398b0e325411c85d50afa16142da856f051a31146078c8f1402324c0b78da7099a522c62e80512a7a322211cc5870b0a16d411c46018e62500a11cc56f047117f661f8bfd02de05822fdc59f00524a14a3045f9883600a4597838323de1f8cb838aae8bef22a462d802918ad08e664a8c45191e2804649828d26ea23644698879257e47ac62e805119121d0411c817d05c20ff451284cd1bdd17be2cf8b8b00522e3a2f6cd7d1801177e19389088baf1bb46ba45b78e3631f22d4cbe1183515b62fa826324b900060008f7e8a1f0004287456380025c922b0c00113dd14c6000856286a300041a84519800241c2289c001193d088e00082228a1b000475c4505800249aa275c001246d028600080a08157000405544a9800244d2250c0011ce9127e0008d9e82af00040ab449380021e6a244c0010fe5120600086f488ef000441f445780024aaa21fc0010f61105600092ba880f00046dd43fd800220da1fac00109250ed6000848086830004b054321800253aa18cc0010f7d0c4600091e2860f000428642bd8002431a15cc0010cf10a8e0008710853b1a3471642998652352a146c7151925099e0728e60847700c401b84310c7908e65e98c932bfa2e42119c3812ac908c60d88ff6845b3c4c780831d1d79080611e824121c1002634b826d001104563bb944b28d204520b1c38115f9014638a97df11b221e446d887d0cfe51e44c091c12e165bf4028823d093e058a0fec59f005107de38a97df11b221e43a686a71a0a26020f3c72d0295058e0a88e6082c3167c75b4155977a59ba09fc13f1d4d052e353861a828b0514b5981b3035e3b0a0a2d3e521ad04f63b891c682670c34bef4121838e06d47e0411d90f606a40d78fa28133114404c86691c6e3e9208cd38924ee0e6a08ac735166d04463958748821306d433440f181e204240e081b50392)) (q (ReplayFast.packedGroup 6 0x4cc44040cf8aea270a025c1310dd900a65198a170a4e294200dc01b2076016c02a805705da0a744fa80290f0a1e04639804b144e16c42478a150846273c24d80cf039e1ec2025c05b00aa2572014ca070036012c14e903b13ea163402c83790052119c41b856f045624bc47488e50ff61e7400f93c513d6255c49689ed130e34fc1be88a7120d08ae354867f078e1d8446991e7282a1dcc96f822b0dce5d7460343c78dc6277cbae89ae86f316341bc83c7109250521e3c3c70ade119a1e3c8e50f3a00ac00f93c50cb227ac4ab89af2d920d9448343798eba119c2c5856f0cfe163403b805b00aa05ec47d85ab12763bdca1a835b19760dbca02871d12ad0c5e1b18b8c85db012c00d903b053a1d743ca87810e2a163402d80550b5e16c4247842313a20bb4bef88dd0f3e0c5c4e48a1b26e6282a18bd425062e272c7178c34862f126c8e09811141d0bb64e68a2326e6284a16aca2f145a264c39c8938853b012c00d878b0eba016c02a84671e760c92025c9f913fe1e3c025422b945626c41bc893482db016c02b87031d7d012e3c4804a82d720f4503404b8036012c81d89f50b1a281c9ae88e913ce21f4a9089c280c35994136838f054206348f9404b805601f49e18423194100a62c084668037006c01487910f262932014c01b107e40ec2d3807b00521864115807d0d7a190c00d858d25be23a443e889d0bba17642ea85b5116e5c14025970b0c8e1a0433e8061142e17ac506406187ee015c03080db094e214442c857b13c64372025c04b00c20a9c3c8894680c3015402b8ec909de3cd2025c791142d006e81d80290456163496f88e710f223a443e889d0e6618642ee85d90b6a0164025805500ae01ec03e801b0d7a19fc32185a713f21c5445b97052dfa5c2c41687471aaa05ac1fc893111e6187c030416b8e2a21e439987472dfa1ab43a78cc509d20c5c17684ef07b63f2200dd03b005208ac2c692df003616342d285a71426282496c92851389006e81d802904561ab400d89a30b4a1e4c511401ba076169400d841700b6015419289f4803740ec014822b0b1a4b7c47292a111ce1ccc3a785f50bba16d402d8055053a27344e783250e2a19dc4e388ef0096015402b84cf2ace05a43e6816d02de05ac6a383d3094a214c4d5944900360b54a1a8950853b4b64a4e8911053a24fa115c78d140d00a63c9903b0b1a016c02a89ed284a00a452a85a50b4e34345158a1913a64dcc3c88a58805300a43c889fe805340ec014872b045500a62c6805b00aa322c2d28d0d144e00a44e7422ba07617742ea85b50b1a01e403b805b00b2009c015805500ae01ec03e871507e238fc47d8d0d0d7218b4322848f108a19dc47488e72d3a21f443c83c70e4a27f454f8deb1a721d2474c94df17b227d402a8dcd00961aa426c86c111e24c8c44a822a87e3163402d80550b4a169c686884511ce239443c92a107e2256c4b091eb12a121169ae9469070226721f8c7150e9257f41f8898f0052260a41fc79114a120f64d78107130d20ee4fc852713ad20de95685b28f9b016c02a80570f991ce602c8057044a4e6c4708fde8c2f10b42b281870af10f3639c83cc8bf70674bfd81a089e75aa46c381af0346415a00cc4f30f260062279c5fb09e60564a5e945c8bf75174a5e87070d72021c2fd848b091a198c18845fba8ba1b5429bc7070df25174b7487f108461a6c2fd4019a8ba4ab412687410d725c349be853728b212dc24580190cc624cca8b86f90c2d208e15187ff05c62a72064c0c922ca459c2dd9092903f546c3e98b8c84eb256413a481dada64f7a404c66911b91ffe0be8a4b05451ff68a7914b0b7e422a3fcc6a304d60ae23f9c05500b640eca1f82908fdf49cc22791e08f9f343c1f4978512b91f2e310819e8f7f164cb5747bb94d60d945b241338f3a04ca2a8c59110e623a44808550847308e42f847b9838206ec80147b19b6a3f9447b47ab82de5b7c412899a8d8309143604375827a0dd23d4d067202e06dc79447a5904a5b7a3b1d08d1e120694828450ba016068c85643218642142c9fc42ff85fe1d8a3cdc959030650b23bdc3f918911dd635a959c8e8b10445ca4723893e1a44a58471184b226d2308d18505e63e5a250c5c9230903762e085bf22fd035606e80d51de511d623a92c3071e55da23ac0c50d461c3413694ab14a61284a1897db02ee00e41e184650c221be423a461187861a8c232826d0eb61844208924b21c911d623a84248e1b0ba40b9938a8e171aac66e92288bf71ae495682b925523d6a1a1c7370685174e2e985fa8e0b249c22583531ee51bfea1f87f08def06ac0e290848deb162c98e89268ddb0ca47fd44f586461d1427a466782621802325c59d128918162c9857305ae098c46b86e30b2615cc0b796af250e234c4118761254a192c972432186424c6a124c2490ccd0aee30282bb06ce0d8c5474605983e2b241b08ba083bb103c0ee43bd8bf617c2172c05726b1082e190813a822f082c1728c76812b025460183bd18e231d4105811718ed0ef6a62820b964a0e0c35880951806279c1058cd318be31cc5e2872b0ef623a41de8aa50c0a31b47e585eb0fa615bc8f78c388c0b2c9412e932f012a300c4f38cd318be502c2f98d75187216244fd935b17090ef61058c73012a300c592838304da1a841838c6d28be) (q (ReplayFast.packedGroup 6 0xc8e2ca879928fe4b7a0e6c6930d221a546348c61137630da066c89d268d032e262817d0eb6032c31183fd07ea0eac1f784e481970f445e3854718d6032ca2e8c4e81972c8c1bf87370d6213140b489d913ba04c42d08d4311ce23ac98b885f0fb2319c27d84f9039a1bbc26984d10a5614a406680cb06464a2c1959242898b2c8c170817d285a59b41ae94dd094a02741c28bc70cda09cc5948c4f18d61cd435884c51a861c0463385070c5a0fac32281270071141e474887d1546141c3048c648a0f1e3c3188c6918c2141c4a444c5989e2f1c59187370d620b840be875b07fa133445481311a86239c42f84fb07a213141fa84e5006e5da22a3c2e102fa1d6c1c2873d247650b42a383f521c510de3418b2305661cc41bf8e0c80bb2c8c35587fb18d219fc3e680c50d461fcc2b7876111b64cbc43e805d0796318488386bf076210da02ecc69067e19fc02e47f3a93a1fec6348b2304c61aac19f867f0e9a031435186270fe61fb463083cb00b91fee06286a30fa616242f5847518c23004633867d0ea62c8c3f986ab04c61fb2313c56f0cfe1d343ae931d0d46031439c8c011646098c35587f30c4e2e0c1e58c670fda31823f9c49729691fb65fa95130cdd1f3638d871d18c20f2c5c147398a821ce423a8747a7b21284635473984da1a8c183804318c2319c23a93c10f1e0dbca2f8c648a83150423a44a198d234fc63086850e3609b439988e911ca4cbc3ce93c50ade4c7406284a1114a4db47074733822e58cc5e347258b4e00661f7801881bf3a2c84b80df1ce51c161ff91c88bcf19b433285e581de0c422eac5d50bca179c2f08238868b0b5c1a246f58a42203200dc01b10451bb600d87fe8473006c11c45d38036174a1dec01b077911d600d84748c37006c30d45fd803617f2004c01b001108ee00d823a8dcf006c7c346c180363daa356c01b1f51081e00d82068caf006c65f464580362b3a31bc01b0c6d028e00d80a28c87006c57040038036000a261c01b098502ae00d80aa8c7f006cb474635803643d2144c01b051112de00d84b68c3f006c68445f58036265a2bdc01b1161159e00d89ac8ab7006c61344e38036138a2a3c01b0c69150600d8d008a63006c6694477803611da274c01b19e1135e00d8ce28983006c60c44a580362dca250c01b161d11e600d8b0688cf006c26043f78036159a1f8c01b14ad0ade00d82b687b7006c52943d380361fb21e5c01b149d0f1e00d8a4a875b006c43543798036290a19ec01b147d0c6600d8a3a8613006c51a42ed8036156a172c01b14610b5600d8a20858b006c50e429d80362842148c01b140508ae00d82c482db006c1d6416b803627a20a5c01b13b504ce00d89d481bb006c4df4039803600e2049c01b0125033e2e285c31dd901f600d898c80f714c418c880c80f301e46f28f3c80f339247de407781ba12848c0405b80b646dc2e491b280b716fc1844059a362413485c40578d4e052caa486be80571114457402983863eba013c1af1dd100963549044803700ac013867f0036125c014802500b21cd402accdb258d009e013801b097627d2015c9ff0f22009a012c0290b3e00a42d0858d004e0764012805500ae28242be8fad0f22033a013c0250052006c24b81171076009c02c87350b2a277c4fc84cf005615bc481878f13ea17ac90a89ea80b300944eb402b89ae172a013c02513ae00a439a80270b1a009408b883b0036125c01580590c7e08ac358892c80b300a43b8802b116a006a015c01b004e00a43b884790b1a01dc02d8059005601ec03e878f0b065534265813307961914ba797930c5a24bc474932f02d62e3451e935b122d009e0128117107601e400d85470052015402b8599028a40a47998391038646da012c01b053a016c02b80252872146a012c0290ee2006c24b80590b1a00940e781d9004e0a4416a816d0a4a16ac41b92d913a20bb42e7887f23ce4b7c50f8827139505b62d5805900521dc401281d900b6015c460816d05ca0b541488027039e163400d849725b2274417685cf10fe479c49742ed943627247758a2c85ab00940ec802714660a440e7858d0036125c16a88eb0f3e173c2d592d913a10b969d5883685ab28cc014963313490a4601281d90522009e00d807700fa0b52012c5a7004a009c47e93c2804f169c0138291917600a2013c01b096600962d3801b08de0a441728025004e16ac0c0875b0f1e274488f807900ee015402b807b00fa1c1428642e580360a742d580290ee201e402d805700fa150c46082e525b24f0c3ca42e58036015402b82910f1e1bd216ac8fd0f1e4f0c265429d8bd2176c172422ba4421dca099c01b0fa6527c3688290819f15bc00d84b113fe033c32b89d68053281c03c805b004e009402a805700f601f4a1281330f121e343c587f30c8625743c285b1030215045498029045631cc4d089431372289c1b8860484571c5416a8527141e284c4c58739126104ce3c68133003601dc013802b00fa1e2c1c284cb0fe658f49b7877d09ca0ff2099c78b284a006c24b807900ee016c02c805500ae01ec03e84cb0fe6257435d858d0f0a115c1668789067a0e6c0e78133149a26744b7891106ce0a5a099c91d04560a740998a2d132624e43858c72853b29144d289470e162942099c573026508ae50f898f126a1c2c51341338b9e) (ReplayFast.packedGroup 6 0xf8493081570a3d0eb60308ddf00c21a84a4f820f032a0b0c0ed40618f120182183c7f110190186130847506460eb435483a1060e131403084d309a20dbc2434061898a0984350806089a31314130830709a2134e9e891f30fd64d540c38e6c89a3098435084c504da1c343aa838f1c8a0634a6e82e4898b098435083a10f220eb423a83231eea14ec356836f071e5994a8b92ad0d52121e1df928111d221f4a9082908873155420d8290875b010c13042fd8b26045a130c3ad0f12098419186a100ba303c2c183a12a9a324c6408b310cfa1d4c355826308720a4424d86bf115e482443c82fd18b910e633e80c529a6125c3f642618f120eb419186a10ea22e446078c9304c20a442c480c52b2e32045988bd30cfa1aac13188930fda0ac424b96ec84c30c8c1d082d316621aac1308438882b1a0420a8b3089035b3c0ce44399042511a20ac6ab04c619ba1d6c3ad18160eb45c684150f220174191811705a60dec3b588e52402511c59644158b0636fc1d68b8d0df21dc43508791082a0314bc993cf2f4e1ab41cb83910732060c47195e11451105619183ad0b0636fc39083a118fa11146058599093619f41bd810c875b10546df872108720eb2222d209025d10e61918415074210e4474932f10fa441ca9083b12f260a4221cc59926b9105602e841507421c5c191867d0d5237142c888e912264cbc43e83b10c0654840f982910b121bc220ac05d06461aa41d08dc511d210541d6c3ad1809105619186a92b2e0a4413083a0875b041c5e5432386460e863c88116873b46cc82690ba86ff18448d243478b661454192407780ee427c84e85bd21410c8e3c78323191601742988dbf0b065e043c48c090df22e2c647837b05a61cac2cc877711ca4804bd8826316550c8e2c98c8b064615bc2c4829108360d1c60480430e562f341c088870fc6239c0b488792cda3d921a3c3230b120a444918de28647322c2c986a1293e2e2c3c48c8f0e560c8c604816f05a6480c59543238d42527c99c847502d20a44196841b0ae23a6a16fc66d0f06498a148c32317fa00341488c450f12310c33f8c410e2a1e3408b82df186a1cfc58a86bd2f160ddc5bc8347071e0e343c18bbf0c0a5d4402e8a99129a5afc0b491d7261e30f21a3c291188a0b7c46843238522311416f81e118690b7e00684e705be310c33f8323022e3104243872f06fe2ff41a3845086ff0b7c6218291188a0c8c08b84e7090e00342cb867f21e62c54bc5837716f22efc2738131013a10da191c2910f1a311216fc3a105230a4458a42d986f60012148cbbf05222ff40838c4085230a4400686bd05c22efc39b92b711d2239c43e8609153234fc61d964d088a3102148c00d16f22efc4648c40801b0e7461f879318820b7c62285f7022e003461e8c4318820a4416f8c450b324b7c472879d0e2a1cb461f82d900ba4c748fa8b5502d2002454c42d98e2a30fc26d82d9082a2a6216cd1ff16aa0b645bc42df8f1630fa148c117188230fc61a84390e2a00341918c3c801b30fc148837f05be2c5400694db187500363c58c4518822de43c7859907061ac42da872b188600343428b4b17fa0d1e2b7837926390b7e21c8c4116f21e4c08b8487240e2efa148cc3f05221e3c621429198820a445fe878b068e3112148c17d075a1d0416f8c3b18820a4421cc78b18890a463a0817d05c2120402e82910d0a1cac2cf926306de25243bb43ad8f1631141d68c35188210e43808bbf020e2ff4262868d196113160838bfd07021684397871505b2501221ccbbf02fa0b7c61d8685186a1e2c62285a118821cbc083945517fa239c1708444886f2c6c80843ad986a017462087150f1631149db837f8f26045a1a3c107177d0bfe95e84e109c60bb41d64261893639e20fbc53d11ce21e4afe8b6b1f960e045c39807122653c45bc83b1092e36820e6ca83020e2ab202ecbc703ee066463581cd18d21e2c633834718ca2c8c33f806f18020b5c08b83710d560bfc1b28aa300ba189c61b88ff2fbd07de0cc878d18d507363c48c6b033301bc2f640cb8f261752037c06f303201bc0658c6700862e0c59188c9178d032e0378b230fa630dc5e380cb18d60dfc39b878f0f22319c63281170b321a04c03849b18c2009418382b31545032e3c4806f98ce2c8c065806f27b231ac3588bc70e8e1ce461b8c691a7e318438d93c106de34d40cc826111d1032e037870d18d211d45e380cb18d60e143c5957727a247cc632870302ee00e435d878d2c7a2a7498e8c4f18ce07dc63140cb96462e0c5e3837d18ce10e469a406f98d22c8c5518c6700de319435582b301962e0c1b3897c81972c8c5e3843710b631ac2a38c6280df31a45518c67068e13141b38b8305c22c8c5e3873106fa1e2c6358d3511ca1e745aa856f0f26128435681cd1c12141c3a080cb00dd12861cb83910f3507366348aa31646319c1a384c506ce2e0c5e3837d0f1631ac69a88e50f3a2d543c9931d022e15bc47388790e620734193833b06720e343a584c30a4a0d320e6cc691546319c3c98b23068e13141b38b83178e0df43c58c6b1a6a23943ce8b55022e073498e875b12b2188426884a11cb91346365838f0db610fc7908078898b2c8c32f88d323ce2f1c95b878b18d512862da8d7d18022c8c17084a10e56131463185070e6513165918e55178d))))) (q (q (q (ReplayFast.packedGroup 6 0x21cafd40b381b202ca103c479040d14661a986448a0f1b9c46644fb82ee00e227ccf8d032d138e27c875d09c60d9c1b18a8089f32a145dd836116c90dde5dd837716091396298806e89c71eec5af40dd8d46037418293b8892701fc24944d595e62d741b38a6889a70dcc1be8b08876f3b641db44d1a32240240e18f1a898b2a1c5b3449d87060df45fc449386b20ba49f144219cf61a6220fc41f201641740dc9192883f1ee482c81c71f4510760e381c91d7508ae06281db1ac61564204822a882b0e9c4a943e182be58ba1dcc6fd0e0e14721dbd1311db2404c18e9178875b577c0cb414f829e0394674438981ba5c3a1b6c6bd0fe10cb6129860f228d03d6229840901ea1dd4391959c86473e2c7a181c51d510c0e8c99003038a3c5a17ed17b038a3c4a172c621031e1b32150c83105370a6c0df81bb1d790a6e76981c51f490a1e143838106fa2d22143caff07062faa12dc4270eb2534cbc9861b044507ee3ad840704e609c416284b30d2a561c1f4851525ae4e6401c8195031a3a8a0fcc5ff0a8a07ec12d8c0f172217fc02f81f916620d8c16983770f2e527463b425b9722096c5e982d10a8a01bc64a8ab106ce22441948c9284b711d40fc41fb83f632520fcc1f9188908562ce849c83f308545c8871f0bfe15140fd8c950aea07e4644825b14025f7c46d887d0f420144649425b84b632520fcc5450bfe07ec64a81f918ba096e38f94fe83f315142ff81fb192a2804502871f050e07e463b85752fbe234c95f9357099a169c12d41f98aea25dc20d871f09360e24bef9457104e4fcc9bc83b711b607e444088ad109a173c3238a471322053c56b428785fa15142ff81fb192a15d44bb8ab10cfa1c7c2c68287181e096c266870f1bde4e2a143c57508360d8c3b488d3257e16340b78557099a096e392953c842b2e446478291042a32542ba89771562096c1b18c0f0a92599a12dc57512ee2ac416386970d0e1c7c3b488db11a64cbc912967903e6599c14d8c0f04b60b4ca2042158bfe15140fdc06f004a017a0fbc117019f164c2cb8c4e816f033c79585c71ddd01be3c880250086085408b81f700de02dc0578290816f010c08b85910cfa1aa43e9869f0b1202dc6e2891311d20ec443e95d70d7d02de08b867d0d521d3c5568b8d165a07ecbbd825d056623a48f6932f0fea21f420f842123f60a1c05b86c283ef01bc10a87910086045c2c882a105221f4c7e5804318fa0cfc0fb8bca8543010c08b80af8d5202bc24d841b1cf2154210ac3a1008601bc012821505221e3c6458aab0e561a3c20d8591065a2cac3b98e2d11ca1bac9509808842b010c0378591004a1f4c7e5878f18f6322c5558b8b0e560cb43b98e0b11d100ae0159520825f09cc0bb835a8183136cbcf86ec817f5e341fa819a815f15c408b40818d6e1d5c3a085b107de006449992f70a6e17ba030c0bf0611009603087d305220184057821501820c8c3548081024e1a84a4f8195004a0c24158818b2cda161c2b79781022e0f8420e85a910fa106c2a840c1818202ba012c0af004a030603087890fa631143508061293e161c08b83230936018410a86a1293e02040c5966d0f125e040608dfa804b020403080af06060854350949f031659b43c485870ade5e043e9817d06461d5409784dd05461ca43a0811705221a041f08025160216a4158841b0dbe154463c825b1bfd009610a868109360f8401285910b5102be3508061293e02040ca813703b602bc1ca9510826f09acb5b40af80c21a84a4f8081031659b409383ad0f125e043e983230d7a1d5409982e5015e00c409b836d07720a84097c12f07410ee64b183e9079e5cdc045893a86db05f410a968a85430a446078bd300ba1d4c340841b19122cc4353856c826f0184350949f010206543c497810fa60c8c3aa86df05420ae415882150a321a9416283a1025e0ee420e88ad254204da097c0610d42527c040818b2cda15bcbc087d3064604bc20a836c815f1d5435080610102049c099949f031659b40c881950f1200e418480af0c420e1c249809885cb121c30d82e4890f1ae454e44158d52017420d93a30aa22ffca138b2086db04bc354805d1ab2314a040c0610fa60a440308081061608544ac836d082a2f2c602810718f91056191836d00c21a84a4f856f2f020e841f0c5f30d521a0424d805d08361544426887d1aea21d420e825b28e90db6191806101020c2c10a89590d42527c2c387892f02045c6fd849b01830174607875108361052040c061010207cc10a820926aa03041b683e106460c9c3c486a100c205f43aa8dfb072a02ec16282a30e52246464943e18d420184a4f85870ade5e04191811700ba106ca90887d0aa102ee018802d01760c221b6c06106931f4c14840c180c25e043c486a1293e161c64b80c0826f01749bd8c5c81830184350949f0b0e5e043c485b30d420184a4f85870a421e242b797810fa60bac19182770eba045c1dc8833072e0e3419d80c1248a2d8c354805d08364e8c26a40c19f2e469486b91b706da051c80c882b20d21f14a3189732051020603083130e1e33d404087890d42527c2c387d306461af48bb8397071a0e5419d81db0536531c0c6861b069203041dc8137093611f2060c06106261c3c3508395298e020414d861b06760eb40ed80c101264d4c381817d0eaa) (ReplayFast.packedGroup 6 0x19e9ca819c80bf00943ca4055a1be015402f80671d06037a033c05f00aa3a0c84b80d92bbe3bca02fc05500ce01a413b806f01aa3bcc73980d9212e0c64149907d215a017c06b90a1071e42eca5185ff04061f943f488130f8e0cc48a6831b1eb2054c7e340d780de3bcc06c8395212d01be03795df01bd02be3108135021e066a037cd9300aa147c12b860d0681015686880e11ce6577c02a405f85f20bc47ac815d2141015606b90d101b63bca021c1650d8900ae0c38e3c804b1394015806f004a1cac13080430d3e4f0c3c7858904ca1c842cc8055258e017c083837b1796244c6fc94f080bf2dac473887911d24cbc602935b1d2501563b884ae80870a4427280250ee201bc021878f095d010e037802509ca0994340849b00de0094395859900a900ae272802500de09943c7802b008601bc0ef8024808701bc01283490e5602bc2cc802480570d24012817d00de1cac02185832a9a1dbc331867b00be04342c6859507ee159417184db0056304a086c72b015f609c963405f804a1e3c3b884af00dd010e3c78c09069200940cc80af004b009420487890086017c01287891562010c0868789074255342f5856f0812303c5c8805d04be0b4c1b0841b0aa1102601287910f1204340218117081201742c18c0f17a65a0c9048521248a1ab462e809d0722507a204cc0f156214945e941f9835e393a086c789188a04349e18721190104363c4810d0fa63112086c0250bfe010c02f406f8f12324c0128aad021a13944cc878f191607e4b43928311d61f64472920100de160c3c487910afe484c5c681690d5a546c0e78c15241a2ee2086c06f09ca26640fc878f19165a1c94188e910fa1e440868c7283f35dc4037410d8b065484222406f83f20434037899883f31e243c88c7300de07e2086c78900de1e44639810d03f330c4664802515ba07e4625852517f107e63c485890fa617ac0fc8cd4821b01bc0868199004a1e3c645879118e61644a0a8aad11ca4804605881f052104363c78c8b0f2231cc340849b03321644086420585c608121aececd20960aac767433b87de1c94bb5851b29ce0ef219cc49719c217042de8f5685db0d74a6e86650c4d0a76049855b1f55077625086d10daa1b243c584090eb60ce44ac85e52c5607742078c7e83bb0ce4ab7878b03ba1e4c20480030da21b2417684d70abe0a72176c2e106720214a8b878b08120bb477e855486731e2c0ee87930812000c3c7833b071a0ce4261974d0b1511b619d83390125103e25d85b286272b64189440985c210241ae840f03ba1d6c999850d08da11bc28d44098db60b84207866504da09c431884090c460b8420786310cca09b4138840904e6022419c8085129e14ec01c4409812210442048ad9111d18c6207942d04e209cc16286770c6205cc01c84ed0c4518c6a1682e12976060c4bc8251061d18b64458f05054a3c4229dc093042614ec4b1440f8676103a313c75b08ee09cc01c440f825225620eec40f05c20774187816506260944311c4bf012507760af81dc84ab09546d6429b8b86045a0e0c29b038e07240e08eb08c2307240e38ec48c1f46ec0e28f248c0755dc7ae45f79d9a41422fad10521ee0be48b845f3847209b40c2839106b517be18a91a68b7305ec26b43d78b3e210a18acf9905e6461a16dc18b00050a7e122823f222d08e60ed83d72a2e17cc4ac85b904da0c54381835d1ace3fd4104810b05b65e7414f884b2a72060c11c42db814a5e1416d80392a0a122a11cc7950c42076c1078d670bea1d042f782390c1a31fa2f7c15f0bdd17d6310863b18fd0b6e052978505b600e21ebc26d062a1c0c1ae979d2a7217dc0c183d70c4221dc043939518fd0f5eb748876862b09b4bce85b910960c541ad83910bea067218ac5f70c421c34136979d2a72076c6b38603062a0f5c31d85b91096060c3ca969504725e1463f46038bee16e4136979d10963fd46b381db0eb605f4b36820f04120ff41fa8129030605dc01c87950756180c2f4848a8c0712dc11c45f784da5e742fb85b9109607643ca45f784da5e742dc884b034217d606587948be709b4a9c81db26aa3eca2f7d4592b1218b22dccd67070a16e22f6c07f0c4206822ddd3952f0a14fc1de413f9d4e2e6475281af027d16e6bb193d08a073de485b44fd8d2a1192246ccd10f6658c4626442f873a102e2ba805c873b3d3464a414b8bda1e4c0af814b08160b242fa82cb04520b1c1cc85210d961b4c24692d71c7e0c944b1850309fa127c21786ed0bf5016602c839d0b7216ec85a45ed8f1e17b40af81950296102c9cc45ed8f2614840c58b768bcf1a54b9e45cf80f23d1c2e383b680b7016c85b93cb217516a60708e6a8b4350641b442fd85fa3fda2c3d20f033915b68068f1f035642c22acce471cae06ac73445578aae167c2d08ab28aaf2b2c2ce8abe816f02dc58945558e860ff22a8d2e5104a51022a4c16f0b2651bc13cd22f11a64afc13c4547a16e3ef427790b28a7b0734545453b89665cda29bc6b5062114c68999159054e3c9a157c2d704c61abc1129347261e204444f81b7055d14ae07f8d2481bb031406e414f8b92053a060c75901810bfe38782fe8a531f3c902452586e61eaa111c4230445121e01b848687f30fe4382451f8cea179a126d45d255a09341f780190d721254117874125ee)) (q (ReplayFast.packedGroup 6 0x438ca3581e52f0a0c4c27b891f072e060c4ac44f78cca376c57193ad2d7606242a54313830e062cb5d891e83cb19dc33683fd02fa123c49d920f2ad602241c9831303c90b462a88b2d05a20bd68ff84f711b50b460638c5905661624168873b2ede504c2f6837d026224343a884cf1a82400c27b82f50f5d15461c2838f0f1a1e141c88c73165a0acc2a88c0b0ab70d9423745518ffa005c98d911887f34e44a9a938e863f4f04305860284cb1c3c1748d5d007106f66a783f923a503663b180d920661d8c06c81bd1dc503ee84a8fef035a455a063c78d022e031c07d8265063e149c5e7431f84ca165c381873f0efa1dfc8db8359282640a40d681c321ae55ac79940fb8e7e43ca063c77d0e060e141ac817b02d247e433295770e7a08dc39f941322da154413286f30f160c7c2b7818b030e031c4ac839b1bb649dca528613185a234c95f95a900b9031e1c283950e7e55dc38191f904e60d640b9803904ca1544a09873d046e0c7c0c3818d02f6139402e856f070a1e2c0b486770cca1c0c8b682650e7e163cad492a5257e237443f86e90ab6119407d80c707860f042368aed15a51ba624b97850b96031c865431f82f601742c78573063d1b9e2b9805c863f0c7c8dd455b8cee199439e873f2bbe1fbc23245518efa099439f877f2826165c098901506fa160c87985272051099639f870304ca15443c6916d15691546132873d0e7e1e345eb8ca316660df4bf2878b194909962a8873d0e7e1ca4381838527a21e2c1328a8315762adc55c8a630cfe48a43858225113a260446585c31a7109961c2873d0e7e1c0c2ad8bdd195a47e41ac8b37158605ec112837d04ca1df4899455b8e7a1cfc62a85510e2a1e2c1c2873f0e06156c57d8bdb0d560acc1ac929102f615cc5ea455b8aa21e2c1c2873d0e7e1c0c8fc8359158605ec2ad8b3519360df411285730b2618b68988acd2265156e39f885b1641154639f8703070a4f44256873d0ab6195431686450f16216c2a846e58e16301a371c42909d118e6562835b06b219b413982e919e502a606880a90dd10fce81189a72035099e8ac906522f618e474b41c589360a42038c07105e60fcc296806c807b051c01e8266804f071401346df83b2066a36ad76d00b91b461f68ef88827104c0b280928d931ea43648edf03723b22364c1c3037a3ec2189c70f24c650b4abb807d0cca0fd40c58f690625142e23d8022873b3aac2e48eac823b0474285905c82ab00bc0198154804b00941ce442f804a10ba26ac02509a913e601284f886ef00941bb44e3804a138a362c0251e750aee01282ba8d7f00947a646b7804a37ca0f1c02503c51ac60128b708d5f00945ab46a5804a2ec2350c0251d391a7e01291ae843f009410f4699804a4652003c025000d1236012848c8d27009488f468f804a2a52343c02516f5008601280208cfb00944a5467b804a4c7233ac02529dd19be01289748cd300945dd465f804a2f9232ac02517bd19360128b428c9700945a84647804a2bc2322c025167118c60128ada8c5b009465a4623804a30ba306c025197117de0128c168beb00945ba45ed804a331a2f5c025198117960128c948b83009459745bd804a2fa22d1c025174916560128b048b2300945fd458b804a30922c4c02517ed160e0128b588aff009466f456b804a2d1a2b2c02516b9156e0128cae8aa30094659453b804a2d92298c025172d14960128ba08a27009453e450d804a2eb2272c0250b1512ee0128b1c895f00945bf44ad804a2af223cc02515a911be0128c90888b00945e84433804a3232218c025190d10460128c5a881f00945c74409804a2aba102c025181907e601287268347455c1028fee82d739440b581a903f105ae72f81a31cc5028e0b58ac501460d7c218843307430ba401c438b9726045a1aed0a30b9246321a0d19b0aba2e4a078c0f101320b0631083ac8233104408c40e781ce211c40184ad00e20b02086c1890db1025601286bd0f29014e01283411722014c3c6809480a700945b08b6b171a0d045c88053171e04343c58b8b15ca19fc12b805d09b65584148849b0e165f1c5c4410d86822e442d88053804a2e3c3a68b8d16c21cc45b583411722014c5c08131021a01743c681170a422c342cb85af069740a41a4d2b9298215e21a0cb8d07162d82198c5f51ec10c6e2b985970e2a1cbc29388092fbd0b8e39785270cd10b4e3ab86d901e21dfc289427d84fa0b4c742827b1ced0b4e141827f21cd09f687e914304fa3a3a154c191030615aa149c04f02861e9a132c5970b263272130c59723a1097e1ae85f684af15cc0b785930f7e234cbef86e30dca51142a940d581aa3ee477281c3213500963c8802484631d4408642158b3e0172102c1c7038645a42448f0e833300bc0cc846d02be18d20efc72f03bd080e1498d4c83bf1c64169864a834f17b43e54199812611b410240758eca1d9c37186e50c9a01d41a5415d882203dc049410d85ae0dcc08641538b46202c300410d899e195410a84cf10e103860ea86a3018a119c09b863e81b70aa472540c78c5a14c2014c0c7054200a476e40a781d6034435d80a72ec903660d881a71d9d035e8cb80d7039206d477140d79e2206c484b40d59c0206ac118406f80de3b4482b81b3206901be0378ee503523c52037c1a5037e4282034c94f08f1) (q (ReplayFast.packedGroup 6 0x483c36d8793022e0b1c1cc828f1536052c406428f9146139205bc38f073203c436d8793022e0b1c1658399016e139433d86b51536110c0ce814b0da60d0205bc793058e0b2c1c783990eb21b2c369843f093e13e431086cc808b011405b87590b1a0b2c35a86db0da614dcac140b7808a163405b417989ca1ab205bc793058e0b2c1cc811709ca2a6c36d86d30236203429b814a808b0a3c3c986db02f20e6416384e515360e3c3c581170d3e0b24165844302960d3405b888d008a112a1a0cb4d093d05e690286d305961d6429b86cb071e1e2c08b869f073205e415c80010abe0e7a0bcc17902f61b4c16386cb05961d6424f86d70db60e5408b878b073207bc33e834102960fec8d44443858e0e646c08586851f1e4c1474351abbe0672147c38f0732045c290878b0d5a491427287590db60a3c349835105dd0a3e00888a28267045ca6782db06ca2d8a022c451021e1ad409980450b561454ab7828f0d8238fc2214451811e4cca099c6b5021e0114ab7828f0922228c8608133088755dc0554441aade1b3c7af85c70661082e39a86548407082c10143fb8bf6160427c413fad5a0bcc09f43f386f205ec56684d6849f0bccbc7407185e601c46fa42418a2629fc535836914e61cdc414942b2c5908be296857308a1082e1058b8c84071a3c5c64141849e080a077c319194d03b67ea82a71d79034e0c6973d09c900ee30d8e428023004497680ed073603c402d80a52bbe08e407780d3010e0224045957705821fdc120822f15060eac74b90bb22b240548998141047a00ea1d5c38106fa29a2120cde717de498c33686770916039e0b980df807217f405cc3eb0756155202dc0c727dd00461dd95df058203c4bc2920f272a037c1cd808b010e0fbc00890151d2e42ec8ac814104fe00ec11e82412266545c885403b807646cc85d805b03a24c8c3ee87e1261a039c24c80b880b746cc2da805b00425d5c35e8f832355004626983750f1620149c493f521be06b472f8fdd00223fc21f7d00b232606b485643bb8c421fdc1d640158d7a0052160c00b058203ac2f193e285830eec160800a87bb029408795770bfa4ae21ddc7f700150ed625785250ae2168a1d9c7150a9d0dc61339192847f08fc1229114860f0c1c1f94361895a2a341b18a70867b17dc25683610a610cd6603850d06c211e201ec03d1fb90cce2c685b9192d0c762cc97a284cb0b9c13243079036110c21d8e5a85eb374c23d86c685b71ac408b4067abbe019a168c18305b500662da893307de006412684df0a3604d4362842327c60c1a091c4532c1e048a166c60f20250a4e19e93ce84a329fc3008adc849319ac0c397ac84871a1c2ba8577173507feb3689672d6a33d20fac173102d079626380c30c7d06fe995805c81f305ec27240d7834212a40cb40b583ea1792058c0b120823bc40df90da81633b6c7df40618d464efc0308038815f1b84a0d40578e5a015a032c8ff26ed013e3d288c6807b0a9c763401380260acc596401383ca1af400980158196017a009c1e506261af406b804f016200f41ca805f0b6a004caef8586802709dc7098013171a082cabb80af294a035417881a6802709dc7098ddb05d6092420286cd01aa112c00982cd049e37540d3828303121562009c0d301f203cc3d88015034e156401d8441002601947de9083047e0a4a009c14d03a219843ee81ff29424c3441c856d0bfe02d41fd80130775005614182431cfe395c00a8e68834f41d47e681ab1df500f6058804f01ae07941898277073600f4aef827d034e082cbfe8b8c834f0e6c12895df2aee5ff410b40b183ca1af40ec805e809f0e441c781e5070e035c341838d009e18844ac8b8d1dae0d9c0f985890b0615fc12e81a7256e02c4bfa88e8809f079435e805f0b6a0e341c380d705a242247db814305ea176c2ec909121260ffc02795df095638441998131063a14cc83f88692a2e0f7483743338b120d9c0c489591719013e0a1804f1ba6399401d828320de545c83f87bd26150bd67db8143009e42546888e312bbe5e14732909100760a0c220906f2a2e41fc3de831d0b522f04847842308c50b460f286bd00be16d41c683870eb60b446888e312d4a55a4aef93952f0a0d4c0a68dd301123e841de81d10fbe1f8440a884705ea394c22084a72c3a0fec7f48ff31fce0ed4303945885eb05340d78de72a2e445c14f831d06690b461c681e50d7a017c2ed85d9176e0b448af8feb03563c2c24285a70a2e3162168c1e50d7a017c2ec85b501ca07443f0884705a23fb48b281ab1e1a577c2428e8922ba1104b0e42d183ca1af402f85b501ca07443ef93130a69035e0f2831304ee1af406b82d100be176c2ec85dd071a0e3c2da9149229644f400b908b01ca05440e887df102a4c4c29984e702763f8c098858916060bd419940d78d7a0dc201ec6bd01ae247c06c908d1e12017c2ed85d90c424ae402685b522a645547b684e729c200f21b8c05f2286384c1cc8345241e03c418085a702710d168518f17120a069499990588627578424e8b5a85a30e441c7908b2232453c1d987f703663c1a105c36706c2188a0f2cb2d03ca082c12e82b30d062f3c1b888ab0689082e2ad81e58aa2302cb1e90f3165a0acc2a8878d18e61d5c13b86bd018e55dc1688b8d02fa0b84a16926307fa5d3410581731ed2) (ReplayFast.packedGroup 6 0x3435580c708ea0f6c7098ddb026a150c3da96e1024607ac24b84590d764fbc2d8847f24f616346ae8fc5099a1b0c45692a100ba154c06c85730889048e09181ea82130e648f9810881db0e1406393ef004218841c283990f1a1e0402d920f10ee384c0bd818b08ae19ec22540d986fa01e411685c50a05016e3ad835b0d9a199421f4021870a0084abb800d01b20acc06381a906b20d6c17482730072016c243823680b7003406c82b3004206a41c281d725da124c02d8a83072e097c1be822d036e03b20d4c38503ae4bb402d95770f1a05ec0c38157046e19d4167415782e655dc0bb8039018e121a02dc3850f1a47cc2f9956b0f02115c0c281db2a2e061c970867b059d00861c2802100b6031c3c3866d07f20e6a02dc0210eb60e6c0ab86fb27220d62010c0210d9a003406c82b30f1a031c19f817702f605ccabb839b00b600e42d8848721e608dc06d81a901da06c417583fd27b20da47b4946b022e2a0c415856d299e04c441a896d235906c679893890cc106a615681ad03620a9475a4021818e4fbc23d95df001a0364159878d018e1d6c1cd92ed063e022c4ca8a8302fa0ff4b7d807d24c650b4010837d07ea3da408b866501a60d3206cc38501b1068e0d281a91e2103de37f92f681b303dc0d1891f01b24e441cd41a381ee068c7a2817b0f1a03dcaef81a31e8a031c9f782af02e64e54043812b044658f40bb875b2aee13e48fc80390a163da41e181f88447120c242817302ee1d6c38782e706aa00e40d084f90912116c1d741a3ac7a05b609c813b010e178a07bc0f701d64bb207bc0f702f60924a098dfc81ef03dc2498dfc81ef0abc3c6817702e601fc0c381852aee00e40b680f703460ea4231867b1e1e3fbc0e19156834755dcb098237059e19ec23a84250cea087413e899f03860aac7e840f78f1a061c0c2817302ee55dc01c816d00fe031c3ad80f703463a041d1943f084a088c1aa81f983f20a8a0d1c0f70346197433182b50f0d068e15c854b0346100c6ae867a8573199433b84ed0a9505b6abb870f02da59c41d391f9046e199416784690cf50abe3c680c702fa0ff417096fb05be0e14a16926305aa1e1c0b992b90cca3da4250891f25da577c23d808b01a603ec2b7867b082a11aa0ccc037033109d62b9854884cb4f04301424384860ed2013c1c7004d08961be82ae83eb1374368416784b2104a0a5c14910cd006e35c801a801b07d43c68433001a052c19f8117179a3e143028b2a801b003464781670866052c2b981e18f1a045a0b3c1e103ea30243c68385179a55dc595837d044a320c402961302ce2b342808f232369059eabb96130c720fb40b34225979a0df430c8225046e18b20fac00d191d07860068c8f029616742c9878d1846078465241538b3e21bcbbd400d979a054c5c581f50296167c21994550eda23949428c090f3a00342a091ff155507d62198b8b0e3a0e040a581170eda26241a18c09001a1a3423a8aaa82a72f3439b83810296167c2198153022e51542b9865b2856239460481690f3a0b849c58aab28222d520a9c433179a0e040a5859f28aa23a44729285265e00342c2843303b212c4a4e8aab1cfa302417081f502a60e344ac808503e605fc30e8c7b286a34f40c496d482ff1a6c10686e282a712c42c2942d24c655dc0bb815282cf05cc27d415389d218720a5c14b02ce1e34278414b8866045c0a58f230a42315c02e8c8b179a04c42cb816709e230241b9815317160d2c04e82dc82cf0fcc02e414b80ba2f340a583f309e1052ebf881170866052c60485ad1656059c0b4894d29d22e2c35088bc82cf10cc645814b18122cacbf88117112e4bbc46f94092e9600320a5c5ad070a187a08dc7f907ed02be3a6879d015e22e205bc82b06d101a6ac585f080b316c400c404599c20ce47c885bf1ea900060008059031601142c087930f160e3c1cc80690b6603c2034c069000201640ca8793022e1b2c36d80450d2a02dc21f85e70dfa1c1c08d92171ee102de034800100b2062c1c783990d9901a63108059808a00042c087930dae1b2c3c5869505960e3c1cc80590eb655dc1ed92ed057209cc034819706b21174132927b26a207ec2d9406980b21d6c36580450d2a0e3cabb83db057209cc00082cb25da1b6c0c6817309fa00e41d1832480b3011400085810f26045c36586db0f161a541c7839900b2483c03480ab0ce60d1c08d4069808a00042c08399071e0b243c583950db61b2c3c98059241e1a5416593510d8a123c069850102ce100202cc581032e577c2269747068e1b32000c2c9058e011436b86950db610a41ca82cb01a21e4c08b8399000220340a580690342066c1c780590f1657fc1ba957702e615ec80e84410b9e1312000c2cb008a1a5436d842901a21e2c1cc87930d960e541c78001084652d4283848f068e14040b3818905c9000602286950db610a43c583990f261ab408b86cb072a0b1c1c7875929e60de4213971f000202840c482750882014a034c0690c650116022838f016e55dc3ad86db058e0b2c1cc92ed02fe1b2c369849f033a05cc313828f87d21b020bfc0b7071e01143c984e50b56187a022c38f016e1e4c022877105960e640bc817b02fe0344a0986cc816f1b6c3c98117008a1dc416382cb071e0e6405b809f241e0a3c34984f902960dd41a6428f816e)))) (q (q (ReplayFast.packedGroup 6 0x4a40c48d67047217642ed82f5176e017c068808b020a12141e781bd1c3e356c028405f9fea00e4125809307be123a028d047044e43bc05b90ae803f0b84b36826d070a0624023895880130464028801f04da0e4c23a867b00be045c2cc801f063e545c3ad826d04be0e14386836900120b5420b8169030a55dc0bc836f255a0efc3f1805c82c30e34203405f8bca10cc186801f08ea014402f937511a64afc0b081170012058e0b48b6f00b90586136801f0725017e2b78379091901460d4801f88ea10fc02f816100a25fcc0bd837909ae15bc2c6801f11ba1e7c1488117000e126c2e597752489014623a805f061a10fc003816102c6014462381bf000e2f9c1d288d880a30f5c0b4847500be0c3421f816102c6105421985b5000e4cac2ba94ff1b4e236c46984cd109a4afc224932d00a21634644893318b91056003848d003e236c46c88d3109a21e495f8e59082a369c224932d16de13342c6833300a224cc6674415abfa2f0a1ebc05f000e10cc2ba809503b200543384163800e324a0b0c43f00be0c3433f84750d52058c0b0836f25c247cc0b4838117822f8c2cf85750f4505861eb92e123e605a420a97c902c22f8a1ebc007012a00541c897f3082a007cbe4867111a62f8c0b483d682c7017c219841d06de4b840fe8162883b017c18684332b2623943ce97df0ade0de40df405f88de110c02f97f3087e1c6420e843f0652111220ec41d12120e0432f4443800e179221fc40f171a017cbf98433000e10fc220ca8716ce0df4579443f861a001c0df88d323ce564c5c8443388ea0a4220ec6a90b3e45aa20ac6d508dd104e79c91a082bf203c91c40bfa1e6482487985b121e61e34003815f017e001c1a880a52bbe12020afc6210336043cbc640bf9f5a1b6433d80bf02be062420940bf8f1a370439f87572f1a02fc26f817d2f2a04fc02944139e9e150a201c90502934504201410d8c4204320a1c14d028605247e386211eb1101e78a82f31d5d0b3616686111e6e070c81643038606107480581c31e39100eaab8fba880311541b641c9804e06d40e48eb287fb164c13c865885ff03fc27785c30ef50b760098630800b1aa40028a60841b0c9c3a441f183ba000416e85551c120bfc10681f087f71254bc2848a857b0af42d943f9818a035a1f9c1eb0962025207bc12f2aee03dc17484e881ef1a6c214957706b205cc274405f8d7a017a02dc6bd00b5008635e8020800f1af400340598d7a03da00cc6bd00b1003635e80188003000400640a981520032176c2ed001907760ee800c87db13f400643e38a6e00321a3c347001907ee0fd800c87871af42ea40818d7a02021dad7cd00190eae6d4800c8013002400643a98c6e00321d3c54d00190e86291800c820b1af4082439f8d7a2da21c9c50500190e16b1c800c86d313ac0064355898600321a5cf5300190d0672e800c86731af470943318d7a376a192c6bd1b050c7eb33800c863b159c00643198d7a0e4a173c6bd23ad0b7eb1d800c85bb192400642d588ee0032165d39900190b26ba2800c858f5cec00642b98d7a47da15ac40700190abe35e95ce855b1af493b42ab91660032151d35100190a5635a800c84bf1a5c00642498d2a0032111c6910019085635e84ca840f12fc00641f9897200320f5c4b3001906de3c5800c83631af431d41a98f2600320abc6dd0019050602e8ab1052210242ba8160824721dcbe0812a82331e2c00340ed87562a0a069c5731b55017e003805e80b7016c069859f00ba1664a98811681a7001c598405b800e034c59d85971692016cbf98b4480b7167c02d40d3842a5fcc18e40c7884612c440384632bbe124435c92732d35016e2ce8b3a8043008446991e7001a001c596805b1662167c9ae407d83b203c202dc00d000e2d140b19592804300346c78b2c800f031c1c293ef0b1a0e143c68021018e0034bb7963d165a001c02d8117001a1a6409185c080b70e14063963d2ede016c3c6875b02fa0ff4931942d09420fd47b490e30cca04640698b9e800f0e14a0990f30f1a001c0a080ed09421394865807c828315ac59e8b3326e62c62076c0ed02471c54bef88d910f21e6457d95fd15cd03b62c1864d0c8a0a1425d40d98026299202dc3850f1a016cb1e941321e6008408b90cb270901f686a9027035a46d202dc3852c7a504c879878d0042075c976805b022e432c549405b870a031c1cb83992c7a504cabb90f32ede1e3401081570306061c11b90310d32045c86583b72306409c8d1852b1f29010617383a0804300841ca8385018e016c0be83fd05c25bec9ec807d24c602144a790e31bb63da433295750081016e1c2802107321e3406c80ed00b605cc90780f908ea384c6ed81352942042652e866080b70e14010839923e60d641ad8e1305d219b409a805a81db03640768021070a04bcabb83990f1a048c8f98359032e04247098ddb1a9a1bec17487b5040d048e0b980f9031a00e423a83db0d360f0c70994a508ca0c6430a40d981da00841c2812f2aee40741ca83990f1a0cfc1bc81a10336577c0a081730072036433d8a9b066239bc13b916d05860a541b486fb10561f9c0918f3f2fd25a2a091d01d024634aca5083e32c25048e7cd91112b8a44ea06cc021070a04bcabb839901da066c0b9803902d20e540d095df06f21e3408b901d0562) (q (ReplayFast.packedGroup 6 0x1f40208029023255dc1cd9391025e05ec0b98047052a00e467983e90d8248d4084407d805255acabb812f005205cc2508183030e05ec1cb818500fe01e40208021023201f414a85b319e60b2411b867b1f1245e411f9191076e14ac809407d86060bf419182cd05e60eac121407982320254020c02902d2008408c80cb008204bc0bd817303b206a4abb803900f20e6c2ed9391001201f4aef9395132a498cbfe80fb04fa050203ec10900fa10ac35c835680fb096422587b103620ae407b856d08760a4203cc0090052483cabb812f02e600e40d481d900820cc40f280790bb207d4156810880f306a419c8029241e55dc097817300720464215807905c2498c12a866d096e02e42474079805207640d481e5241e01e4079839f021101e6014920f03b206a40f280212aee036c0d38119008205ec19c8345203a05a419f855905062a0c1ca85db0bb22edc03e80791b9a090203ec1a708060bc406a404180520764020801f01de06a2020c0290232029402080d12aee2654931866d01ce02da020d785005300a402085d300f901060148089008207641a840898052188436f40418052008415085dd0d9900a6a168ac523e604643ad812f06b20d6c02082e90cda02240e9967d092600a405980a30b66258c1f486c101ea048a059d1f301120e640108193285a0d641ad8665158a1bec097804101da0e8cb4481e904fa2a0c0c88e4d2cfa124c6fe864f0052074c0eb8703090e258c239927f1b160bec3648e0504022a4c1ff87110c4a4e1c988822d01663902076c089025e59f41ad86770cda123c1ad866d0cee04bc044967d09260d643878041075e03b401081d7247e1ea2076c44f091d02261ad86770cda19941ac82e90e1e04bc02091f30eb603c404480ed032e577c36681350a12021c1d7845d093d03b6a1686210d9a26549764089833a066caef82e480b729cc53a851314fe054c52d402180b60dbc010942d06b20ba40448001073660049c792ed0d9902261b7805b004247cca16835905d2046404440db97de52941cd408986de0884076844106ce0c0409a938f031100861b7805b0042046406d82872bbe4e54907822101120e6c13280ed0d1a025408c822106261c5408188c50f3a50243b082310ade0b22081c3270232083408892e681b7016c1b780db26664e441cd80090672000206dc11904420dbcabb805b0042052400480ed06ce1104931817b008e09cc0b9836f24c619b4010811900720fa4360809503b9016e010836f02320a1c2498221094204bc220967d00b600240bd818701da0d9c37384d080b70dbc097835906b61c0c020805b090e2b0a02dc11904421284220836f23e603b41b3812f2cfa124c1cb8399052e036c57c402183b206a4010836f01e2016c1de9785003e03be00481e480b70dbc01080f1020607241cd836f0042007c07881c9035203bcabb80112afa06d40e3805b1f6a0a947fc410386de0084aff80f081df06a41b780ef004204641cb8395001203c40819391003d040e1b780f103fe0044bc281b5038e016c35c833b07ba3edc159855681df07641b78009035200841cd83390662040c0f6870301de0d6c0f281c883db06a4004833106720dbc010835923f203bc3a09463039103be33b866d01de18aa081c36f03d9008600485db03520f0c0ec836f02320884076810308820d9c010819b0c420c02010c00906de00840f2814882070dbc081942c83cb4e44999818986720e6a081c1d903520f0c2ed802106de55dc097817300720464110837924c603ec118840b0896143c04e40fb8cee19940b9810308c207940c483c108da2562010c169023208841bc800906de577c9ca87f7241e26549318103028208c42058021056603ea118caf7163e0df45e1422788160a42110c1bd0b220df42b24209912a33340d7830683ff10b4b8b89bd257207640ff85a52e2e10b44de85bb003d07fe3c697f3070d0726907801e8383403c0d790b4837b0e0c1c08594837758ac0c581910db102c635d8491269e1b1433d80b0804f192c01384ba836716740b784cf0e5e0b5c118813106e609a4405885d09e9057e237878d18e601740038c0b04ae2cb2013c6a702de1a0424d8b6f2a8221ca00fc027003d047e11a91b681d705140998dc081531c542db40a7861a1d8204cc3970131005604c80a70732064c0548397022e00548ea83708153026405481d9022d02a608f85b50132029c1cb83990052064c20f963d012a099c2c9815f1d4203ac054415f89fe15e402e411f8b6a029c04c83b9290600a40c8819301d6057c20f8397061e0e64b1e809504ce166408f867c82bb045c37386b08247048c0cf40a78132029c0ec815d097a499408b859300b9057604c81d90732029c0148397012a577c1b840a7814e46f480b81bb20cd029e04c841f005258f46c58397014e03ac0de81b3036e074c3c6815d0e8a0c9412993ef17e608aca8884e2837b58f4975878d03ed06ce3c690630d3a0a6c8d9415f86be19943368562823f097c1f14105809a0b0476e403f807e047a05bc66d0cee147c24540278392009a02fc2211f25009e0138ebd03663ef2014c1c1005101462ae8002808f325c2d9801f82be1322004c009003e09b4931838f03fe545c107820925860b843868941023259b40bb97091a7e0bac19f8277012a011c1c885b50c86) (ReplayFast.packedGroup 6 0x1a401a86990dce013c208809b202100d6034811702fa00d4441888110fe217c3ce8d8f0b82104402e89850f7e19a201ac58d006a17341fa832e806b16342e681cf009a585c585401985ce06c2006c0350032015c1488681000e00340ff830d022e014c1b18b090d56019202bc757084e160435d85af0235006600380570032081402e841102be06cc2ca81df0a75015e0af878d0032045c02b8363000e014a02bc67f000e015c02e8573014e2374171800717fd015e2cb8593182100660f08007006a015c062800d052215dc24d86810032057c05391c111a64afc0444057800e028c02b85b12c7a108c126836f02be170402984310532111202bc15f016619fc051803500f6359c7fa80b7014e236c44e887d0cfe001c2d88057175502de960826f000e15bc0258480816700640f040a383c216d40038291001a1a0424d857702be029c8e088d3257e0204044cc072dbe0d8c5ce407b871e58f201ac007016601ec2da8035000e080cb1e808106de0cd427180890532170203dc035000e01ec15d85ad09b65584051407b800e080c2b9867f0b6a00d400380a31b1e236c469889d10fa4afc91286bb084616c4040805709c6508c603404b8e7e16c429c4035800e028405c82030146149c05b804b00f6555401a803302260c6c14982ba8097012c03dc007014202e41018527016e04b439780a32c56165cb9082bb259a01ec42e8169021e4a84bc6856f2b4d02e600380b2816f02dc003815a816f001c2718007014243cc3c6821f040a165c0988373086d012e00380a121e6076410f8397016e080c2fa852728ee012c27140b7800e076410f80a121e60e44101852728ee4dac27140a181420cf203dc0070f1a087c879807b016e04cc585962b075902de09982ee80f743cc05180070eae1e141c6878309c602dc36c813b2c562a5c03d8196816f05b4279832900a502ce3c6821e8147001c0ad800c81430d841b3836516d9017e8c7900703863c62026c5b3000e1e14026805f02be01a608b82db16c6106412b90ca80cf1604148404d8a4217a42f085d91b1614fc033800927f2031c4fe829107c2013410440678a4217a42f085d91b1607fc29f80a1018e0a44205806700d23eb2050c5210f1a009204fc39d0b9206947a4408b85724f7c0d8407d8d460fe203ac16f0ae609e403a400d8f1a045c3c6807d001a43cc045836d027216bc20882db0b2e40a404dc1310889022e3c6807d00a2003487985af08220b6c130407d80ba003420882910f1a01f423782850366162a03ec5bd050a1622006c78d0019013e1be8376804f16c439f807c801b00342d682910d764814be3842d07f60f442e081170862009c44d88af0f41009e0f383cd0b110036b1e8291009e16c41488681004e1834326849b001a197c237870b0bd5013e2d886810b162c2424d800d0cd21b9423740278522013c2b58081004d013e1b7868104c61aac08b96df009e175c43940898a26191c42d850c80fb14a4060407989ca10e40b4867080e70874738822302ad01be82d90070372463a036c0bf012900de01b815480c704840e0405b871a007a02ac45f0141014624b80512f4e16bcab087010b0216bc08b85390de901460db81c5022d0136aef810c807b010c014838f0042046419f838d00a2577c03c803d1eb23dbc7578f7701c605340d28f4b02f6090413d8f632a2e01f47b3403d80520e3402880792bbe010c1c7803d1a22425c0d1917520a60634aff80c900d900f6014838d00a201e4aef80430042046419f806f0286091401e94dd09ae066c2b780cb00b601547799043009a25c4080809b049e14bc3e087c90b421f5440c882f050205c419b836b0e622d2c1178ba680b715bc12280e300c6041402d807104f618a4824940d042d018e071824512e2040412787c90f86168440c882f0fba0a0419b836b03a21cc45a5897b174608bc297403d8052010c1c680512bbe01e403781430042046419f816902f606340318fad0112038c120827b1492545c01e81ab1a4e3c1201ec03d15d2191c2b9807281133f1c7798d2701fe1bdc2d0957b14bd018e028818d02f605a40148043071a577c03c806f048a050c0108119025a57fc95c806300aa072c86b8ef30fae1f6cb0d8d6b009a4c5c4768df528d2094429684d5174e0acc0d4406389ce091402181430042046419f80e3048209ec031910f1e66545c89b807d854e2b92031c071009a018c4af866f1e6e15cc0a5406f80de4284b06818d2bfe038c8c391850b8a01b203cc0292bbe010c1c7813f02c201e417982f900de44fc85090f9031a57fc0a39517062a0dfc89185c5047a0a9c4b283670b8101e602180292bbe04fc1c78f591ede3ddc071814d034a09141788f4b1ec605ec0bb818d2bfe4ccca8b831506fe021c7b385c5013e0a9c0e884350fbe194434c8f8f087a0ef2028c043032e00a40d080cb02f60d4c08c875b012a0ad4272404785e6090a021c3910053010408c8029012a0002014c0410052046403c807d0112498ca5d81dd0cda09c41398f5b07364e44021817b02e6011c1478038808705cc931827301a2022c1cd81dd074209c433694bb05c205f401081190072010c320805101be02da028c75b090a05ec2d982bd058a109407c834d022d010e33b866d255a0fac02180b700a2558a044c029011226549ca408980f2))) (q (ReplayFast.packedGroup 6 0x76402580371b1e234c9128035250e511c0b4805d0afa19c2048c0510122013a049c2b30d5625f403f40918122002403f830d00fe024c1b3804a812701fc8d088d910f257f40384091808a0cfc029807f0cfe5e2c01a403b80fe009c0ff803a80ff01fc02c408d83fe009a042c94f02fa1a6c26c849702fe10a40429573078d01fe012802100120b74ac988e910fa1704304840880fb02842938202809302cc08b403b861a06fc46991e7007607f401a403b9682018c09e9592806700dc23a806d018a00cc305856f011a024401b8475058608ac1088247009204ac0d0803b033e00ac2c692c104de06040b481cf04a61a8c7fa8469076207cc03f809500fa48240498095223601c2049c6a90ef223a447288eb265e1e743ec80931a7a104c5c383631809024e222920d082101f62b782c680931a8c0628ff51fae11a2019c0c50ade01f4019804901260684085819c81271a8c06281d70732024c7fa83c508d101260e980a2806701f401980c5006e15bc024821b073208ac051c125034101f603e8001293a009a03ec6a3018a00dc2b78ff50076233c02440378ade030401b81d500fa08ac093820f01c100de004803701460a42060c0370ade19ec05fc0c50d4604dc03e8129024e08ac31f820f004e0d5203ec6a3018a377c0d081d303ae0e6404996ed1fea0c1201bc1ff0ade01f401b83f70b5615bc03e8037011202fc0ba80c129a6037425a8ddf03a6024a060c1172e1202f205fc56f00fa045cb84819f018a02f203ec1170ade049c904842d0a42022405381cf031e0aa4b8984e10732163412d831d052201f4352849b2d0e0f6205ec29100fa1abc2bb81e2800f001c5d74015800e005205cc00707cd02de00383f2816b001c0f840b3800e4752058c00702f102b600383328157001c05a40a7800e0b42012c0070049028e003842e8137001c1a34095800e0dd2047c0070c5d022e003828c8113001c3564081800e4912001c007000501f6003869e80f7001c59f4077800e522a038c00717a501be0038a0480db001c1c3406b800e3322034c0070b6501960038c2080c7001c5a24061800e330a02fc00717cd016600385e480af001c5654051800e324a027c007172101360038c808097001c5584045800e303a01fc00718b900d60038b30804f001c04a401980520e344ac400d87d20fea005c1f9040e11b2003c1b7004e16c4003800b001a00643c687850b5e00d495c803f004e16c4003800b001a00643c687850b5e057c177811705b6106413a8b62807f002c00c800d004e16c4003878d0f0a16bc01a962b2c4a0eb201ac04d060211ec242961701fa042c57a8035008a3eec7a09005200e03942e4803e808b06b47a890a7214a42a486282ff09de42ac0358c49031a1f043e3849b0946399c42087b72c460f5201ad003231a463c8c58f7b06ba0ffc6984027801a002c0138dc1023a1e3400c97850715009e013878d001a58ac09c92b90692023c0cb819b2bbe0112013c6bb0f1a0064006800b000e1d5c39f80270c420eec01a9333011e021c025974b042a560a025c10f2f1a02ac20093cc806b0034003800b00321cfc01383bb0c421e340cb819b240a00d4b9383e5008b0abc0584035a40a1cfc006851100b202c2013d4991b82147408e84df2c2d0066006800b21e61e340368865281a1aec2d886c5280e024c0ac8dc1272a0472006c00d0f0a003400585b121e616bc0af81d3000e006409c805f2ad601ba00cc1d9022e0b6c0ae841916c605bc1fe400d8722002c00681830032107a006c00d0033074c0258138801b002c1cb800d03b2001c20f963d030e43cc97c805303ee0dfc0ae91a6801b002c0258539072e0274381830f03060e4420f400b801a00d401390f30f1a027400585390e061c0430b81f7072e0c3c0c8818307221eb40ae869c8017009c006809d006a1aec3c6811721e6001c02b838f071a1dfc005859703ee104462c8051085a011402796bf09820adc0f982910ade515c8e08018809f04cc0759785219a06bc8104045801a009c01a86bb0f1a045c0058597082231640fb842d00a2015c04e838d0efe0e3c71882d307e253a42b495df010a0a442b7816b03e6470413f945715420066a8182e71951002e02b8035004e43cc006878d013a0e343bf838f0d76001c00582d32bbe0674238813303b6540c00c8d6e8017015c01a802721e600343c6809d071a1dfc4a7838f0d76001c0058045026603acbc2961700a24742022c2e72d7d002e01a8027001a0274879878d00ae0e34003800b2f0a03ac0278ddf011631fa005c0350d76003402b8e09004e027400590f30f1a045c1c6877f176e253c1c7817d000e02b440680771e5e4e54b0b818b053e0c64028804521be01c48e84057804e003404e80350f1a03c400f805700a25e14031863c80af009c006809d006a007c3c681f700210156099811e809f03ac0dd81451f5a17e41fb815c804f0034013800d006a1cfc0be80070eae1aec3c685392c7a02041c6838f129e015c03284051282188404683d324c20c2cbc683e909ca018402a804f0c6501964a794830a360c3c1f2806518fe585c6b7406582520c6414e4057929e05f4036832110ca503427286c5280e0664ae88657061601f405e8219009f1a6c06b40358f0a58f43be800d0f0a1e3408b85af02be001c3ab90f3013a) (q (ReplayFast.packedGroup 6 0xa4012400f800a00a40008249001e02dc1a08581056a5c7c96b84290186103423681ee802300a40298011072e001c4f98003001a01a4aa38015003b1574585401b80b2023c2b7811700f60074028872f109e23143ce80af26ee019c03b4015800e005408b4011800a00041cd8029012a00440c38183030a0b2408b8053017a45e48c882f31f1100460028029012a004400380010736362ca3b81d3001a0a5485f80530036158cb3e8223005e00b410e803a803700a40038eff02662a4a008c005000e00041cd8d8b28ee075c014800d217e045c12f83e300222a4c029801585b602043298b6280230014000839b03ae097c0068007217e0f8c014809500d20ed46c59477030e060c0c282ab2a2e00448bc9157232246d47c48083076e0b3c0a882f3057d004605e8116801b00140038001005200340088021073651dc04a8015030e060c0c2802b00360c8c1c2861b059a0c0c17e81750066011a010c011000e0e5caa3805b013260049ca4011800a00a40068007013a000401b811700421d7c00783cb05be031410780cf004a0f24145809500222fcc5e54021800a00a40068007013a097c00080bb277e00dc08b80b300220e6c4a78039005608ec27287ac80230e5c008805a803f0c349ba401d800e00fa006c005000e000408b800d073651dc6c5801d083e02cc099869c803b0014000800d0736001ca3b801b0606001c6c59477022e02cc0998f33236e070c814401b800a00ac0c28187000e362c0538117014a0b2431a8053016602f42f7400d800a001c00083970036003491390eb02ca059c00e822906950036002800d000e0e5c08b9547001602cc003811707de01f408f401baa8e007a006c00d000e0122006c397022e2e4c003954700a9001e0028001000e003490297a90b56006c1cd980127224e5400f401b800e5dd4036400f8b0202fa006c00d000e045cbba97c72f5216ac6d78599001d003600680590116001cbba8016801b00140038001240a10b42d58daf02ea003200bc03500b1003e002800126fe01b4704801122b2464c74b9133012e3c9a006c005052a097c0068308800f003c028800f0036001c02c81170aee10d4021940911a64afc27281630ce1001e0078059022e1b9c002801b0012003c003805700b201ac38a82910eb600045aa88db113a0014031805f06820ad47819347255a0182003c0050522006c004802900861d6c007805909ce000408b85730042009c14a834103d60ad47818353255a008c02680e9010e21940cb812b0096001402c830d00022d5453388db113a001c1b380171d22053c2cd4023800a1d6c15a827304e20b140148353069e07ac000834108460a5402182a32de6123c04d81fb07d20ea417681250a310086002800f00b2045c2b9801b0eb60ad4002801b00520e3400480430eb600041a783530ce2001433b866d068207ac196856100f2008a00dc0050002006c010829105be031413582ab06820b2cbb587d0804301740078059022e0084b6f92a511ba022c9bb4021801e011200dc00f0036016402f806500d60ecc02b401b80b2045c2c98045015601d2007c06f001e001408b805d027a196c4c48cbd176a0a441a182490d0a1a34602853d079602dc042400f800a01bc08b8599000200840218029001201fc1c688e711ca4c5c950879d00ba59ec00d86e7285605a4a6e867107b6003c0be802712b20b840ee9435032a12941f687d10741003e1868b5514c22a0c5568a6f001e5dac554406f80ba045c2cc81bd00de2394950809102d22dbc046829081231afc22294dd2ed6045c2cc81bd00de23a42e080cd0861023600280250eb600a41a982b480ff4dfc08b963300fd0216002800105be03141d388e3004501fe08b80d317c634d457e4079832a0c3a037c05928aa0164a348588804f009c4b3404d800a09243ad831080830084333403b8256108201ac04b008a153c03840318b6a17442e581cf0ade000a013c38d0051006e2a2867b00f1004e39b820a800b01fc00287130e2a02a41868013165a2ab400483cb0512207465e8bcf2d921c2438182250062006c6424005800a01bc03f803507060134158867f14ed001601a807f004e4d7c02688e911ca21f43ce91a12fbe15bc002804100125fcc06c81bf05220e3401d8a6123fe2b9201dd35f0cfe0b840428679164d001601a935f00fe2c24002807f16120d8c01b8b8d006a1aa403f8b0905b2041c5418037006600ec148406f80fe00d41c1804d11ca1e74bef8093011a00248d0806f0122009a049c03507061acc026408d811a01fc01a8383009a23943ce91a12fbe01bc013838301230764484832700da0e6a046c07f006a0e0c02688e50f3a4684bef806f11d221f40138a83011a2324537408dafe65f7c2b7867f05c206fc33c8291154e177c042406f80262ab401a807f001200cc046829103fa2b1c60e8037062d013601a802704665054ac9859f03fe2f8a01ac07f0cfe009c048808b0142010400497f305c20e3c0388051009601bc01a80b900ba1aac12e838d0196253c4b38959012625040f995170252030406388cb0192028c02640c98e6207642da98211daa5a8c5688e350656389c40040c790fa1a24361804d092e05fa060c74d0522089c9ba841b1b8e4792051c21308ce05fa050c04500e2014416b807f0122022c2a78373004e) (ReplayFast.packedGroup 4 0x281a9000601b40028003071a002c4a78391000e02240008009004e0b840ee801900f2062ca6e943507422bac19680b5071202c2005c007001a0b6c0058024801b00340368002801b001c08b8009015a002c0408b0d299e5964865400b80060e44003808900160a442c08069015a002429091a5007a49b40c584708017000c1c88007011215bc1b7800b003e2364469887923ce0034056811500a2013c08b80070102111c038400d80060e4400380890ade002c00f88d323ce014c006801b00a20ca4038400d8006001c1b781172d0e16643bb400b886a009400281170006001c1c8840f05b6016400980890ade14841c6836f0002002407c80ad29ba1ddc47388eb052a4c5c3cf80310b9a125c039800b24da06547968a670d6e2a0c02086308017125c0cb82f71b02027c17c89b28007000c02c80110052022c0058037002d002e08b80070006020402c808b0a420044006858d00d242fc04e800f05224dd446e879f0b9a073c00e80888007001400a80072d0e0044014800d0b1a045c03490bf013a003c14880bd0d16000c0e981d7001626643bb940511ca32f40548e7d075250cc0e6400b827a2d2a001c005000e1484014858d0002045c1cd80030016157458586cd08fa2d8c24285c906f6151c5a58c58802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37588 : (runProg 6 (evenMask 217) (s37588,get4 s37588 0) p37588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h52 h64 h78 h87 h91 h94 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37588 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R Z7246 u52 52),(R u1 Z4 1)⟩,⟨Z888,(R (R Z4585 u42 42) u106 106),Z888,Z888⟩,⟨(R u68 Z1848 68),(R (R Z5543 u42 42) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2581 u52 52),Z6584,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u68 Z165 68),Z3759,Z7412,(R u68 Z165 68)⟩,⟨Z1091,(R Z5088 u91 91),Z1091,Z1091⟩,⟨(R u103 Z2016 103),(R (R Z5778 u42 42) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2756 53),Z6818,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4149 u42 42) u106 106),(R Z7525 u94 94),(R u1 Z392 1)⟩,⟨Z1317,(R (R Z5216 u87 87) u91 91),Z1317,Z1317⟩,⟨Z2220,Z6034,Z2220,Z2220⟩,⟨(R u121 Z2937 121),Z6962,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4316 u91 91),Z7720,(R Z651 u79 79)⟩,⟨(R u15 Z1572 15),(R (R Z5373 u42 42) u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u78 Z2383 78),Z6316,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u128 Z3245 128),(R Z7133 u94 94),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3594,Z7278,(R u65 Z22 65)⟩,⟨Z917,Z4634,Z917,Z917⟩,⟨(R u53 Z1891 53),Z5565,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2645,Z6658,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z207 65),Z3801,Z7441,(R u65 Z207 65)⟩,⟨(R Z1127 u94 94),(R (R Z5148 u42 42) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2047,Z5796,Z2047,Z2047⟩,⟨(R u117 Z2788 117),Z6875,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4188,Z7584,(R Z464 u42 42)⟩,⟨Z1363,(R (R (R Z5268 u42 42) u87 87) u106 106),Z1363,Z1363⟩,⟨Z2240,(R Z6130 u94 94),Z2240,Z2240⟩,⟨(R u121 Z2977 121),Z7003,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4360 u91 91) u124 124),(R (R Z7757 u52 52) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u1 Z1668 1),Z5395,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u15 Z2420 15),Z6386,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3339,Z7177,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3642,Z7303,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),Z4692,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1939,(R (R (R Z5669 u42 42) u106 106) u124 124),Z1939,Z1939⟩,⟨(R Z2716 u124 124),Z6718,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u78 Z268 78),Z3854,Z7464,(R u78 Z268 78)⟩,⟨(R Z1208 u32 32),Z5165,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2067,Z5830,Z2067,Z2067⟩,⟨(R (R Z2881 u52 52) u64 64),Z6911,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4242 u87 87) u124 124),(R Z7641 u52 52),(R u4 Z551 4)⟩,⟨Z1450,(R (R Z5289 u87 87) u124 124),Z1450,Z1450⟩,⟨(R Z2293 u124 124),Z6197,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3039 121),(R Z7043 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4475 u42 42) u106 106),Z7805,(R u15 Z721 15)⟩,⟨Z1739,(R (R Z5451 u91 91) u124 124),Z1739,Z1739⟩,⟨Z2463,(R Z6456 u94 94),Z2463,Z2463⟩,⟨Z3412,Z7196,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3722,Z7365,(R u4 Z145 4)⟩,⟨(R u53 Z1036 53),(R (R (R Z5063 u42 42) u87 87) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1971,(R (R Z5762 u42 42) u106 106),Z1971,Z1971⟩,⟨(R u117 Z2739 117),Z6764,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3880,Z7492,(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R (R Z5193 u87 87) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z5958,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2916 57),Z6933,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4284,Z7674,(R u68 Z589 68)⟩,⟨Z1505,(R (R (R Z5317 u42 42) u91 91) u106 106),Z1505,Z1505⟩,⟨Z2334,Z6258,Z2334,Z2334⟩,⟨(R Z3179 u64 64),Z7091,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4561 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1793,(R Z5482 u91 91),Z1793,Z1793⟩,⟨(R u128 Z2492 128),(R Z6526 u52 52),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3472,Z7227,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R Z7253 u94 94),(R u1 Z9 1)⟩,⟨Z895,Z4592,Z895,Z895⟩,⟨(R u68 Z1857 68),(R (R Z5547 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2599,Z6602,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z169 68),Z3763,Z7423,(R u68 Z169 68)⟩,⟨Z1100,Z5103,Z1100,Z1100⟩,⟨(R u103 Z2023 103),(R (R Z5782 u42 42) u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2760 53),Z6824,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4166,Z7534,(R u65 Z415 65)⟩,⟨Z1334,(R (R (R Z5225 u42 42) u87 87) u106 106),Z1334,Z1334⟩,⟨Z2224,Z6054,Z2224,Z2224⟩,⟨(R u121 Z2941 121),Z6973,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4334 u91 91),(R Z7728 u52 52),(R u78 Z683 78)⟩,⟨(R u96 Z1637 96),(R (R Z5377 u42 42) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u78 Z2394 78),Z6330,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7141,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3599,Z7284,(R u65 Z26 65)⟩,⟨Z940,Z4644,Z940,Z940⟩,⟨(R u117 Z1907 117),Z5573,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2660,(R Z6666 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z214 65),Z3823,(R Z7448 u94 94),(R u65 Z214 65)⟩,⟨Z1137,(R (R Z5152 u42 42) u106 106),Z1137,Z1137⟩,⟨(R Z2053 u39 39),Z5802,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2808 53),Z6892,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4198 u87 87),(R Z7592 u94 94),(R u78 Z478 78)⟩,⟨Z1398,(R (R (R Z5272 u42 42) u87 87) u106 106),Z1398,Z1398⟩,⟨Z2250,Z6148,Z2250,Z2250⟩,⟨Z2999,(R Z7007 u52 52),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z709 15),(R Z4368 u91 91),(R (R Z7766 u52 52) u94 94),(R u15 Z709 15)⟩,⟨(R u65 Z1698 65),Z5407,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u103 Z2435 103),Z6406,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3353,Z7182,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3651,Z7317,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z4708,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1949,Z5692,Z1949,Z1949⟩,⟨(R u53 Z2722 53),Z6725,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3861,Z7471,Z281⟩,⟨(R u96 Z1226 96),Z5170,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2072,(R Z5836 u124 124),Z2072,Z2072⟩,⟨(R u128 Z2893 128),(R Z6915 u52 52),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4250 u87 87),(R Z7646 u94 94),(R u4 Z560 4)⟩,⟨Z1471,(R Z5297 u87 87),Z1471,Z1471⟩,⟨Z2300,Z6214,Z2300,Z2300⟩,⟨(R (R Z3074 u52 52) u64 64),Z7063,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z725 15),Z4488,(R Z7821 u52 52),(R u15 Z725 15)⟩,⟨Z1761,(R (R (R Z5466 u42 42) u91 91) u106 106),Z1761,Z1761⟩,⟨Z2472,Z6478,Z2472,Z2472⟩,⟨Z3418,(R Z7200 u52 52),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3729,Z7389,(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),(R Z5072 u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1975,(R (R Z5766 u42 42) u106 106),Z1975,Z1975⟩,⟨(R u117 Z2743 117),Z6784,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3884,Z7507,(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R Z5200 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2191,Z5978,Z2191,Z2191⟩,⟨(R u57 Z2922 57),Z6937,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z599,Z4291,Z7682,Z599⟩,⟨(R (R Z1521 u14 14) u32 32),Z5328,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2345,Z6274,Z2345,Z2345⟩,⟨Z3183,Z7107,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4566 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1802 103),(R Z5492 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u128 Z2497 128),(R Z6546 u94 94),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3493,Z7231,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3579,Z7260,(R u1 Z13 1)⟩,⟨Z903,Z4606,Z903,Z903⟩,⟨(R u68 Z1863 68),Z5551,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2607,Z6618,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z173 68),Z3780,Z7428,(R u68 Z173 68)⟩,⟨Z1108,Z5108,Z1108,Z1108⟩,⟨(R u103 Z2027 103),(R (R (R Z5786 u42 42) u106 106) u124 124),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2780 117),(R Z6842 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4176,(R Z7562 u52 52),(R u65 Z427 65)⟩,⟨Z1338,(R Z5233 u87 87),Z1338,Z1338⟩,⟨Z2230,Z6092,Z2230,Z2230⟩,⟨(R u121 Z2945 121),Z6979,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4342 u91 91),(R Z7737 u94 94),(R u78 Z691 78)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5381 u42 42) u106 106),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2404,Z6338,Z2404,Z2404⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7158,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3604,(R Z7290 u52 52),(R u65 Z30 65)⟩,⟨(R Z966 u87 87),(R Z4662 u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1914 117),(R Z5585 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2693,Z6680,Z2693,Z2693⟩⟩,⟨⟨Z228,Z3829,Z7453,Z228⟩,⟨Z1182,(R (R Z5156 u42 42) u106 106),Z1182,Z1182⟩,⟨(R u103 Z2058 103),(R Z5811 u124 124),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2821 53),Z6901,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4220 u87 87),Z7601,(R u15 Z512 15)⟩,⟨(R Z1415 u32 32),(R (R (R Z5276 u42 42) u87 87) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2264 u42 42),Z6160,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3003 57),Z7027,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4392,Z7783,(R u15 Z713 15)⟩,⟨Z1712,(R Z5415 u124 124),Z1712,Z1712⟩,⟨(R u103 Z2444 103),Z6422,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3372,(R Z7186 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3690,Z7334,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4724 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1962,(R (R Z5754 u42 42) u106 106),Z1962,Z1962⟩,⟨(R u53 Z2728 53),Z6749,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3868,Z7476,(R (R Z328 u79 79) u87 87)⟩,⟨(R u57 Z1239 57),Z5177,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),Z5852,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 Z2899 128),Z6921,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4268,(R (R Z7650 u52 52) u94 94),(R u4 Z566 4)⟩,⟨Z1485,(R Z5305 u87 87),Z1485,Z1485⟩,⟨Z2316,(R Z6226 u52 52),Z2316,Z2316⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7072 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4508,Z7834,(R (R Z784 u14 14) u32 32)⟩,⟨Z1765,(R (R (R Z5471 u42 42) u91 91) u106 106),Z1765,Z1765⟩,⟨(R Z2479 u64 64),(R Z6494 u94 94),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3427,Z7215,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3737,Z7400,(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),Z5079,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2007 103),(R (R Z5770 u42 42) u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2748 117),Z6789,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3934 u42 42) u106 106),Z7513,(R u68 Z371 68)⟩,⟨Z1299,(R Z5206 u87 87),Z1299,Z1299⟩,⟨Z2207,Z5994,Z2207,Z2207⟩,⟨(R u57 Z2929 57),Z6942,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4302 u124 124),(R Z7693 u94 94),(R Z624 u14 14)⟩,⟨Z1564,Z5333,Z1564,Z1564⟩,⟨Z2350,(R Z6286 u52 52),Z2350,Z2350⟩,⟨Z3211,Z7119,Z3211,Z3211⟩⟩,⟨⟨Z859,(R (R Z4574 u42 42) u106 106),Z859,Z859⟩,⟨Z1815,(R (R Z5500 u91 91) u124 124),Z1815,Z1815⟩,⟨Z2502,(R Z6554 u94 94),Z2502,Z2502⟩,⟨Z3501,Z7235,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3586,Z7266,(R u1 Z17 1)⟩,⟨Z913,Z4620,Z913,Z913⟩,⟨(R u53 Z1877 53),Z5559,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2613,Z6638,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z180 1),Z3786,(R Z7434 u94 94),(R u1 Z180 1)⟩,⟨(R Z1123 u94 94),(R (R Z5128 u42 42) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,Z5790,Z2042,Z2042⟩,⟨(R u117 Z2784 117),Z6860,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z436,Z4182,(R Z7576 u52 52),Z436⟩,⟨Z1346,(R Z5251 u87 87),Z1346,Z1346⟩,⟨Z2236,Z6114,Z2236,Z2236⟩,⟨(R u57 Z2950 57),(R Z6996 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4352 u91 91),(R Z7751 u94 94),(R u78 Z700 78)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5389,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u15 Z2411 15),Z6354,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3319,Z7167,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7298,(R u65 Z34 65)⟩,⟨Z970,Z4678,Z970,Z970⟩,⟨Z1926,(R (R Z5665 u42 42) u106 106),Z1926,Z1926⟩,⟨Z2705,(R Z6694 u52 52),Z2705,Z2705⟩⟩,⟨⟨(R Z254 u14 14),Z3835,Z7457,(R Z254 u14 14)⟩,⟨Z1195,Z5161,Z1195,Z1195⟩,⟨(R u103 Z2062 103),Z5821,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6906,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4228 u87 87),Z7627,(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1431 96),(R Z5283 u87 87),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6176,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3014 57),(R Z7032 u52 52),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4412 u124 124),(R Z7789 u52 52),(R u15 Z717 15)⟩,⟨(R Z1734 u42 42),(R (R Z5428 u91 91) u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2456,Z6450,Z2456,Z2456⟩,⟨Z3378,Z7191,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3706,(R Z7353 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z4732,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1966,(R (R (R Z5758 u42 42) u106 106) u124 124),Z1966,Z1966⟩,⟨(R u53 Z2735 53),Z6756,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3876,(R Z7481 u52 52),(R u4 Z340 4)⟩,⟨(R u57 Z1250 57),(R Z5187 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2105 u42 42),Z5865,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2904,Z6927,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z581 68),Z4278,Z7657,(R u68 Z581 68)⟩,⟨(R Z1496 u94 94),(R (R Z5310 u87 87) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2321,Z6242,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7079,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4557 u42 42) u106 106),Z7843,(R u96 (R u78 Z800 78) 96)⟩,⟨Z1789,(R Z5476 u91 91),Z1789,Z1789⟩,⟨(R u128 Z2486 128),Z6518,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3465,Z7221,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3743,Z7404,(R u68 Z161 68)⟩,⟨Z1077,Z5083,Z1077,Z1077⟩,⟨(R u103 Z2011 103),(R (R Z5774 u42 42) u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2752 117),Z6800,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4127,Z7519,(R u68 Z379 68)⟩,⟨Z1305,(R (R (R (R Z5212 u42 42) u87 87) u91 91) u106 106),Z1305,Z1305⟩,⟨Z2214,Z6014,Z2214,Z2214⟩,⟨(R u121 Z2933 121),(R Z6949 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4310,Z7701,(R u78 Z634 78)⟩,⟨Z1568,(R (R Z5353 u42 42) u106 106),Z1568,Z1568⟩,⟨(R (R Z2370 u14 14) u42 42),Z6306,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R Z3235 u64 64),(R Z7126 u52 52),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z879,(R (R (R Z4580 u42 42) u106 106) u124 124),Z879,Z879⟩,⟨(R u4 Z1827 4),(R (R Z5507 u91 91) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6570,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3536,Z7242,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,(R Z7248 u94 94),(R u1 Z5 1)⟩,⟨Z890,(R (R Z4586 u42 42) u106 106),Z890,Z890⟩,⟨(R u68 Z1851 68),(R (R Z5544 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2582 u52 52),Z6586,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u68 Z166 68),Z3760,Z7414,(R u68 Z166 68)⟩,⟨Z1093,(R (R (R Z5092 u42 42) u91 91) u106 106),Z1093,Z1093⟩,⟨(R u103 Z2018 103),(R (R Z5779 u42 42) u106 106),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2757 53),(R Z6819 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4150 u42 42) u106 106),(R Z7526 u94 94),(R u1 Z395 1)⟩,⟨Z1322,(R (R (R Z5219 u87 87) u91 91) u124 124),Z1322,Z1322⟩,⟨Z2221,Z6038,Z2221,Z2221⟩,⟨(R u121 Z2938 121),Z6967,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4324 u91 91),Z7723,(R u78 Z679 78)⟩,⟨(R u15 Z1573 15),(R (R Z5374 u42 42) u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u78 Z2384 78),Z6318,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u128 Z3246 128),(R Z7134 u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3595,Z7279,(R u65 Z23 65)⟩,⟨Z928,Z4636,Z928,Z928⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5568,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2647,Z6660,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z208 65),Z3803,(R Z7444 u94 94),(R u65 Z208 65)⟩,⟨(R Z1128 u94 94),(R (R Z5149 u42 42) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2050,Z5797,Z2050,Z2050⟩,⟨(R u117 Z2789 117),Z6878,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4190 u87 87),Z7585,(R (R Z466 u14 14) u42 42)⟩,⟨Z1364,(R (R (R Z5269 u42 42) u87 87) u106 106),Z1364,Z1364⟩,⟨Z2241,Z6134,Z2241,Z2241⟩,⟨(R u121 Z2979 121),Z7004,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4362 u91 91),(R Z7759 u94 94),(R u15 Z706 15)⟩,⟨(R u65 Z1689 65),Z5396,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2428,Z6390,Z2428,Z2428⟩,⟨Z3341,(R Z7178 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,Z7304,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),Z4694,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1942,(R (R Z5670 u42 42) u106 106),Z1942,Z1942⟩,⟨(R Z2717 u124 124),Z6719,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u78 Z269 78),Z3858,Z7465,(R u78 Z269 78)⟩,⟨(R u96 Z1219 96),Z5167,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2068,Z5831,Z2068,Z2068⟩,⟨(R Z2883 u64 64),Z6912,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4244 u87 87) u124 124),(R Z7643 u94 94),(R u4 Z554 4)⟩,⟨Z1455,(R Z5290 u87 87),Z1455,Z1455⟩,⟨(R (R Z2294 u106 106) u124 124),Z6202,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7044,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4476 u42 42) u106 106),Z7809,(R u15 Z722 15)⟩,⟨Z1744,(R Z5453 u91 91),Z1744,Z1744⟩,⟨Z2465,Z6462,Z2465,Z2465⟩,⟨Z3413,Z7197,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3725,Z7366,(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),(R Z5064 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1972,(R (R Z5763 u42 42) u106 106),Z1972,Z1972⟩,⟨(R u117 Z2740 117),Z6776,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3881,Z7501,(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R Z5194 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z5966,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2917 57),Z6934,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4286,Z7675,(R u68 Z590 68)⟩,⟨Z1507,(R Z5321 u91 91),Z1507,Z1507⟩,⟨Z2336,Z6262,Z2336,Z2336⟩,⟨(R Z3180 u64 64),Z7092,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4562 u42 42) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1794,(R (R Z5485 u91 91) u124 124),Z1794,Z1794⟩,⟨Z2493,(R Z6534 u94 94),Z2493,Z2493⟩,⟨Z3488,(R Z7228 u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3574,(R Z7254 u94 94),(R u1 Z10 1)⟩,⟨Z897,Z4596,Z897,Z897⟩,⟨(R u68 Z1859 68),(R (R (R Z5548 u42 42) u106 106) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2600,Z6606,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z170 68),Z3775,(R Z7424 u94 94),(R u68 Z170 68)⟩,⟨Z1101,(R (R Z5105 u42 42) u106 106),Z1101,Z1101⟩,⟨(R u103 Z2024 103),(R (R (R Z5783 u42 42) u106 106) u124 124),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2761 53),Z6826,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4171,Z7536,(R u65 Z418 65)⟩,⟨(R Z1335 u94 94),(R Z5229 u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2225,(R Z6062 u94 94),Z2225,Z2225⟩,⟨(R u121 Z2942 121),Z6976,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4336 u91 91),(R Z7734 u94 94),(R u78 Z685 78)⟩,⟨(R u96 Z1638 96),(R (R Z5378 u42 42) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2395 u106 106),Z6332,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7142,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3601,(R Z7285 u52 52),(R u65 Z27 65)⟩,⟨Z941,Z4648,Z941,Z941⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5576,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2661,Z6674,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z218 65),Z3826,(R Z7449 u94 94),(R u65 Z218 65)⟩,⟨Z1146,(R (R Z5153 u42 42) u106 106),Z1146,Z1146⟩,⟨(R Z2054 u39 39),Z5806,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u53 Z2810 53),Z6895,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4214 u42 42) u87 87) u106 106),(R Z7593 u94 94),(R Z490 u106 106)⟩,⟨Z1403,(R (R (R Z5273 u42 42) u87 87) u106 106),Z1403,Z1403⟩,⟨Z2252,Z6150,Z2252,Z2252⟩,⟨(R u57 Z3000 57),Z7022,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4376,Z7773,(R u15 Z710 15)⟩,⟨(R u65 Z1700 65),(R Z5409 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2438 103),(R Z6410 u94 94),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3355,Z7183,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3674,Z7320,Z88⟩,⟨(R u68 Z1004 68),Z4714,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1954,(R Z5706 u124 124),Z1954,Z1954⟩,⟨(R u53 Z2724 53),Z6727,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3862,(R Z7472 u52 52),(R u15 Z289 15)⟩,⟨(R u96 Z1228 96),Z5171,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2082,Z5837,Z2082,Z2082⟩,⟨(R u128 Z2894 128),Z6917,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4252 u87 87),(R Z7647 u94 94),(R u4 Z561 4)⟩,⟨Z1472,(R (R Z5300 u87 87) u124 124),Z1472,Z1472⟩,⟨Z2302,Z6218,Z2302,Z2302⟩,⟨(R Z3075 u64 64),Z7065,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z728 15),Z4496,Z7824,(R u15 Z728 15)⟩,⟨(R Z1762 u106 106),(R (R (R Z5467 u42 42) u91 91) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2475 u64 64),Z6482,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3420,(R Z7205 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3732,Z7392,(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R Z5073 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1976,(R (R Z5767 u42 42) u106 106),Z1976,Z1976⟩,⟨(R u117 Z2744 117),Z6785,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3885,Z7509,(R u68 Z365 68)⟩,⟨Z1288,(R Z5201 u87 87),Z1288,Z1288⟩,⟨Z2194,Z5982,Z2194,Z2194⟩,⟨(R u57 Z2926 57),Z6939,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4295,(R Z7688 u94 94),(R u15 Z612 15)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5330 u42 42) u106 106),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2346,Z6276,Z2346,Z2346⟩,⟨(R u128 Z3196 128),(R Z7108 u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4568 u42 42) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1803 103),(R Z5493 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2498,(R Z6548 u94 94),Z2498,Z2498⟩,⟨Z3495,Z7232,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3582,Z7261,(R u1 Z14 1)⟩,⟨Z905,Z4608,Z905,Z905⟩,⟨(R u68 Z1864 68),Z5553,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2608,(R Z6622 u52 52),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z174 68),Z3782,Z7429,(R u68 Z174 68)⟩,⟨Z1114,Z5111,Z1114,Z1114⟩,⟨(R u103 Z2028 103),(R (R (R Z5787 u42 42) u106 106) u124 124),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2781 117),(R Z6843 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4178 u124 124),(R Z7568 u94 94),(R u65 Z428 65)⟩,⟨(R Z1339 u94 94),(R Z5234 u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2232,(R Z6094 u52 52),Z2232,Z2232⟩,⟨Z2946,Z6983,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z693 78),(R Z4344 u91 91),(R Z7738 u94 94),(R u78 Z693 78)⟩,⟨(R u96 Z1649 96),Z5382,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2405 15),Z6340,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7160,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7295,(R u65 Z31 65)⟩,⟨(R Z967 u91 91),Z4668,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1917 117),Z5586,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2695,(R Z6682 u52 52),Z2695,Z2695⟩⟩,⟨⟨(R Z249 u14 14),Z3830,Z7454,(R Z249 u14 14)⟩,⟨Z1186,Z5157,Z1186,Z1186⟩,⟨(R u103 Z2059 103),Z5812,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2833 117),Z6902,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z517,(R Z4222 u87 87),Z7602,Z517⟩,⟨(R Z1417 u32 32),(R Z5278 u87 87),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2267,(R Z6162 u52 52),Z2267,Z2267⟩,⟨(R u57 Z3010 57),Z7028,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4398,Z7784,(R u15 Z714 15)⟩,⟨Z1715,Z5417,Z1715,Z1715⟩,⟨(R Z2450 u79 79),Z6434,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3373,Z7188,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,Z7340,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4726 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,(R (R Z5755 u42 42) u106 106),Z1963,Z1963⟩,⟨(R u53 Z2729 53),Z6752,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,Z3873,(R Z7477 u52 52),Z334⟩,⟨(R u57 Z1242 57),Z5179,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),Z5856,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u128 Z2900 128),Z6923,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4274 u42 42) u106 106),Z7654,(R u68 Z574 68)⟩,⟨Z1487,(R Z5306 u87 87),Z1487,Z1487⟩,⟨Z2318,Z6234,Z2318,Z2318⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7073,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4512,(R Z7835 u52 52),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1779,(R (R (R Z5472 u42 42) u91 91) u106 106),Z1779,Z1779⟩,⟨Z2481,Z6502,Z2481,Z2481⟩,⟨Z3430,(R Z7217 u94 94),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3738,(R Z7401 u94 94),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),Z5080,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2008 103),(R (R (R Z5771 u42 42) u106 106) u124 124),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2749 117),Z6790,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3938,Z7516,(R u68 Z372 68)⟩,⟨Z1300,(R Z5207 u87 87),Z1300,Z1300⟩,⟨Z2210,Z5998,Z2210,Z2210⟩,⟨(R u121 Z2930 121),Z6943,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4306,(R Z7694 u94 94),(R u78 Z631 78)⟩,⟨(R u15 Z1565 15),Z5336,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2351,Z6294,Z2351,Z2351⟩,⟨(R Z3232 u64 64),Z7122,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z864,(R (R Z4575 u42 42) u106 106),Z864,Z864⟩,⟨Z1818,(R Z5502 u91 91),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6558 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3530,(R Z7236 u52 52),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7268,(R u1 Z18 1)⟩,⟨Z914,Z4624,Z914,Z914⟩,⟨(R u53 Z1879 53),Z5560,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2634 u52 52),(R Z6646 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u1 Z186 1),Z3787,Z7435,(R u1 Z186 1)⟩,⟨(R Z1124 u94 94),Z5130,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,Z5792,Z2044,Z2044⟩,⟨(R u117 Z2785 117),(R Z6861 u52 52),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z440,Z4183,(R Z7578 u94 94),Z440⟩,⟨Z1347,(R Z5254 u87 87),Z1347,Z1347⟩,⟨Z2237,Z6118,Z2237,Z2237⟩,⟨(R u57 Z2951 57),(R Z6997 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4354 u91 91),(R Z7754 u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5390,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2413,Z6358,Z2413,Z2413⟩,⟨Z3321,(R Z7168 u52 52),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3635,Z7300,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4682 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,(R (R Z5666 u42 42) u106 106),Z1935,Z1935⟩,⟨(R Z2713 u124 124),(R Z6702 u52 52),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u78 Z262 78),Z3837,Z7458,(R u78 Z262 78)⟩,⟨(R Z1203 u32 32),(R Z5162 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2064 103),Z5822,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6907 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4236 u87 87),(R Z7628 u52 52),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1432 96),(R Z5284 u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2290 u106 106),Z6182,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3015 57),(R Z7034 u52 52),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4414,Z7791,(R u15 Z718 15)⟩,⟨Z1735,(R Z5429 u91 91),Z1735,Z1735⟩,⟨Z2458,(R Z6453 u94 94),Z2458,Z2458⟩,⟨Z3380,(R Z7192 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3716,(R Z7357 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R Z5057 u87 87),Z1023,Z1023⟩,⟨Z1967,(R (R Z5759 u42 42) u106 106),Z1967,Z1967⟩,⟨(R u53 Z2736 53),Z6758,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3877,Z7483,(R u4 Z341 4)⟩,⟨(R u57 Z1251 57),(R Z5190 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2121 121),Z5868,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2905 128),Z6928,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4280,Z7667,(R u68 Z583 68)⟩,⟨(R Z1497 u94 94),(R (R Z5311 u87 87) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2322,Z6246,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7083,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4558 u42 42) u106 106),(R Z7844 u52 52),(R u96 Z804 96)⟩,⟨(R Z1790 u39 39),(R Z5477 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u128 Z2488 128),Z6521,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3467,Z7223,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3746,Z7406,(R u68 Z162 68)⟩,⟨Z1087,Z5084,Z1087,Z1087⟩,⟨(R u103 Z2012 103),(R (R Z5775 u42 42) u106 106),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2753,Z6801,Z2753,Z2753⟩⟩,⟨⟨Z384,(R Z4130 u91 91),(R Z7520 u52 52),Z384⟩,⟨Z1310,(R (R Z5213 u87 87) u91 91),Z1310,Z1310⟩,⟨Z2215,Z6018,Z2215,Z2215⟩,⟨(R u121 Z2934 121),Z6950,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4311,Z7702,(R u78 Z635 78)⟩,⟨(R u15 Z1569 15),Z5355,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z6310 u94 94),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3237,(R Z7128 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z882,(R (R Z4581 u42 42) u106 106),Z882,Z882⟩,⟨(R u4 Z1831 4),(R Z5508 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6578,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3540,Z7243,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R Z7251 u94 94),(R u1 Z7 1)⟩,⟨Z892,(R (R Z4587 u42 42) u106 106),Z892,Z892⟩,⟨(R u68 Z1853 68),(R (R Z5545 u42 42) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2585,Z6592,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z167 68),Z3761,Z7420,(R u68 Z167 68)⟩,⟨Z1098,(R Z5100 u91 91),Z1098,Z1098⟩,⟨(R u103 Z2021 103),(R (R (R Z5780 u42 42) u106 106) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2758 53),Z6820,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4151 u42 42) u106 106),(R Z7527 u94 94),(R u1 Z396 1)⟩,⟨Z1328,(R (R Z5220 u87 87) u91 91),Z1328,Z1328⟩,⟨Z2222,Z6042,Z2222,Z2222⟩,⟨(R u121 Z2939 121),Z6968,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4330 u42 42) u91 91) u106 106),Z7724,(R u78 Z680 78)⟩,⟨(R u96 Z1583 96),(R (R Z5375 u42 42) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u78 Z2389 78),Z6326,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u128 Z3247 128),(R (R Z7135 u52 52) u94 94),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3596,Z7280,(R u65 Z24 65)⟩,⟨Z935,(R Z4638 u124 124),Z935,Z935⟩,⟨(R u117 Z1903 117),Z5570,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2648,Z6662,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z212 65),Z3805,(R Z7446 u94 94),(R u65 Z212 65)⟩,⟨Z1134,(R (R Z5150 u42 42) u106 106),Z1134,Z1134⟩,⟨(R Z2051 u39 39),Z5798,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2806,Z6884,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z467 78),(R Z4192 u87 87),(R Z7586 u52 52),(R u78 Z467 78)⟩,⟨Z1367,(R (R (R Z5270 u42 42) u87 87) u106 106),Z1367,Z1367⟩,⟨Z2242,Z6138,Z2242,Z2242⟩,⟨(R u121 Z2981 121),Z7005,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4364 u91 91),(R Z7760 u94 94),(R u15 Z707 15)⟩,⟨(R u65 Z1692 65),Z5401,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u103 Z2429 103),(R Z6394 u52 52),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3351,Z7179,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,(R Z7305 u52 52),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),Z4704,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1945,(R (R Z5671 u42 42) u106 106),Z1945,Z1945⟩,⟨(R Z2718 u124 124),(R Z6721 u94 94),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u78 Z274 78),Z3859,Z7468,(R u78 Z274 78)⟩,⟨(R u96 Z1222 96),Z5168,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2070,Z5834,Z2070,Z2070⟩,⟨(R (R Z2884 u52 52) u64 64),Z6913,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4246 u87 87),(R Z7644 u94 94),(R u4 Z555 4)⟩,⟨Z1469,(R Z5291 u87 87),Z1469,Z1469⟩,⟨Z2295,Z6210,Z2295,Z2295⟩,⟨Z3068,Z7048,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z723 15),Z4480,(R Z7810 u52 52),(R u15 Z723 15)⟩,⟨Z1750,(R (R (R Z5464 u42 42) u91 91) u106 106),Z1750,Z1750⟩,⟨Z2467,Z6470,Z2467,Z2467⟩,⟨Z3415,Z7198,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3726,Z7367,(R u4 Z151 4)⟩,⟨(R u53 Z1039 53),(R (R Z5070 u87 87) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1973,(R (R Z5764 u42 42) u106 106),Z1973,Z1973⟩,⟨(R u117 Z2741 117),Z6781,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3882,(R Z7502 u94 94),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5198 u42 42) u87 87) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u106 106),Z5970,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2918 57),Z6935,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4287,Z7678,(R u68 Z592 68)⟩,⟨Z1509,(R Z5325 u91 91),Z1509,Z1509⟩,⟨Z2342,Z6270,Z2342,Z2342⟩,⟨(R Z3181 u64 64),(R Z7093 u52 52),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4563 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1796 103),(R Z5486 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u128 Z2494 128),(R Z6536 u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3489,Z7229,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,Z7257,(R u1 Z11 1)⟩,⟨Z899,Z4600,Z899,Z899⟩,⟨(R u68 Z1860 68),(R (R Z5549 u42 42) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2601,Z6610,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z171 68),Z3776,Z7425,(R u68 Z171 68)⟩,⟨Z1103,Z5106,Z1103,Z1103⟩,⟨(R u103 Z2025 103),(R (R Z5784 u42 42) u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2762 53),(R Z6827 u52 52),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4174,Z7557,(R u65 Z422 65)⟩,⟨(R Z1336 u94 94),(R Z5231 u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2226,Z6070,Z2226,Z2226⟩,⟨(R u121 Z2943 121),Z6977,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4338 u91 91),(R Z7735 u94 94),(R u78 Z687 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5379 u42 42) u106 106) u124 124),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2401,Z6334,Z2401,Z2401⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7143 u52 52),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3602,Z7287,(R u65 Z28 65)⟩,⟨Z942,Z4656,Z942,Z942⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5583,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2662,Z6676,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z219 65),Z3827,(R Z7450 u94 94),(R u65 Z219 65)⟩,⟨Z1151,(R (R (R Z5154 u42 42) u106 106) u124 124),Z1151,Z1151⟩,⟨(R Z2055 u39 39),(R Z5808 u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2817 53),Z6896,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z493,(R (R (R Z4216 u42 42) u87 87) u106 106),Z7599,Z493⟩,⟨Z1404,(R (R (R (R Z5274 u42 42) u87 87) u106 106) u124 124),Z1404,Z1404⟩,⟨Z2259,Z6154,Z2259,Z2259⟩,⟨(R u57 Z3001 57),Z7023,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4382 u42 42) u106 106),Z7777,(R u15 Z711 15)⟩,⟨(R u65 Z1703 65),Z5410,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2439,Z6414,Z2439,Z2439⟩,⟨Z3357,Z7184,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3675,Z7323,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z4716,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1959,Z5707,Z1959,Z1959⟩,⟨(R u53 Z2725 53),Z6740,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u15 Z295 15),Z3863,Z7474,(R u15 Z295 15)⟩,⟨(R Z1231 u87 87),Z5174,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2083,Z5842,Z2083,Z2083⟩,⟨Z2897,Z6919,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z563 4),(R Z4254 u91 91),(R Z7648 u94 94),(R u4 Z563 4)⟩,⟨Z1473,(R Z5302 u87 87),Z1473,Z1473⟩,⟨Z2308,Z6222,Z2308,Z2308⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7068,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4500,(R Z7825 u52 52),(R u15 Z731 15)⟩,⟨(R Z1763 u106 106),(R (R (R Z5469 u42 42) u91 91) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2477 u64 64),Z6484,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3422,Z7206,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3733,(R Z7395 u52 52),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),Z5076,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2004 103),(R (R Z5768 u42 42) u106 106),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2745 117),Z6787,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3886,(R Z7510 u52 52),(R u68 Z366 68)⟩,⟨Z1289,(R Z5202 u87 87),Z1289,Z1289⟩,⟨Z2196,Z5986,Z2196,Z2196⟩,⟨(R u57 Z2927 57),Z6940,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4298,(R Z7691 u94 94),(R u15 Z614 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5331,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2347,Z6278,Z2347,Z2347⟩,⟨(R u128 Z3198 128),Z7109,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4572 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,(R (R Z5496 u91 91) u124 124),Z1805,Z1805⟩,⟨(R u128 Z2499 128),(R Z6550 u94 94),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3498,Z7233,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3583,Z7262,(R u1 Z15 1)⟩,⟨Z908,(R Z4612 u124 124),Z908,Z908⟩,⟨Z1865,(R Z5556 u124 124),Z1865,Z1865⟩,⟨Z2609,Z6630,Z2609,Z2609⟩⟩,⟨⟨Z175,Z3783,Z7430,Z175⟩,⟨Z1118,(R Z5112 u124 124),Z1118,Z1118⟩,⟨(R u103 Z2029 103),(R (R Z5788 u42 42) u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2782 117),(R Z6845 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4179 u124 124),Z7574,(R u65 Z430 65)⟩,⟨(R Z1340 u94 94),(R (R (R Z5248 u42 42) u87 87) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2233,Z6102,Z2233,Z2233⟩,⟨(R u57 Z2947 57),Z6989,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4346 u91 91),(R (R Z7739 u52 52) u94 94),(R u78 Z696 78)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5383,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2407,(R Z6342 u52 52),Z2407,Z2407⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7163,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7296,(R u65 Z32 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z4674,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1924,(R (R Z5663 u42 42) u106 106),Z1924,Z1924⟩,⟨Z2696,Z6690,Z2696,Z2696⟩⟩,⟨⟨(R Z250 u14 14),Z3831,Z7455,(R Z250 u14 14)⟩,⟨Z1189,Z5158,Z1189,Z1189⟩,⟨(R u103 Z2060 103),(R Z5814 u124 124),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6904,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4224 u87 87),(R Z7603 u52 52),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1419 u32 32),(R Z5281 u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2268 u42 42),Z6170,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3011 57),(R Z7029 u52 52),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4406,Z7787,(R u15 Z715 15)⟩,⟨Z1718,(R (R (R Z5421 u42 42) u91 91) u106 106),Z1718,Z1718⟩,⟨Z2454,Z6440,Z2454,Z2454⟩,⟨Z3375,Z7189,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3692,Z7348,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4728 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1964,(R (R Z5756 u42 42) u106 106),Z1964,Z1964⟩,⟨(R u53 Z2731 53),Z6753,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3874,Z7479,(R u4 Z335 4)⟩,⟨(R u57 Z1244 57),Z5185,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2100 57),(R Z5861 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 Z2902 128),Z6925,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4275 u42 42) u106 106),Z7655,(R u68 Z577 68)⟩,⟨Z1490,(R (R Z5307 u87 87) u124 124),Z1490,Z1490⟩,⟨Z2319,Z6236,Z2319,Z2319⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7076,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4554 u42 42) u106 106),Z7837,(R u78 Z797 78)⟩,⟨(R Z1787 u39 39),(R Z5473 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u128 Z2483 128),Z6512,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3441,Z7218,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3739,Z7402,(R u68 Z159 68)⟩,⟨(R Z1070 u87 87),Z5081,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u103 Z2009 103),(R (R Z5772 u42 42) u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2750 117),Z6795,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4122 u87 87),Z7517,(R u68 Z373 68)⟩,⟨Z1301,(R (R Z5208 u87 87) u91 91),Z1301,Z1301⟩,⟨Z2212,Z6006,Z2212,Z2212⟩,⟨(R u121 Z2931 121),(R Z6944 u52 52),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4307,(R (R Z7695 u52 52) u94 94),(R u78 Z632 78)⟩,⟨Z1566,Z5338,Z1566,Z1566⟩,⟨Z2356,Z6298,Z2356,Z2356⟩,⟨(R Z3233 u64 64),Z7124,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z871,(R (R Z4576 u42 42) u106 106),Z871,Z871⟩,⟨(R u4 Z1822 4),(R Z5505 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6560 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,(R Z7238 u94 94),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7269,(R u65 Z20 65)⟩,⟨Z915,Z4630,Z915,Z915⟩,⟨(R u53 Z1881 53),(R Z5563 u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2635 u52 52),Z6654,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u65 Z202 65),Z3789,Z7438,(R u65 Z202 65)⟩,⟨Z1125,Z5132,Z1125,Z1125⟩,⟨Z2045,(R Z5793 u124 124),Z2045,Z2045⟩,⟨(R u117 Z2786 117),Z6871,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4184,Z7579,(R Z461 u14 14)⟩,⟨Z1349,(R Z5256 u87 87),Z1349,Z1349⟩,⟨Z2238,Z6122,Z2238,Z2238⟩,⟨(R u57 Z2953 57),(R Z6998 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4356 u91 91),(R Z7755 u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u1 Z1663 1),Z5392,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2414 15),(R Z6362 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3331,Z7173,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3637,Z7301,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z4684 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1936,(R (R Z5667 u42 42) u106 106),Z1936,Z1936⟩,⟨(R Z2714 u124 124),Z6716,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3839,(R Z7459 u52 52),(R u78 Z263 78)⟩,⟨Z1205,Z5163,Z1205,Z1205⟩,⟨(R u103 Z2065 103),(R Z5825 u124 124),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2859,Z6908,Z2859,Z2859⟩⟩,⟨⟨Z546,(R Z4238 u87 87),(R Z7633 u94 94),Z546⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5285 u87 87),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6186,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z3036 121),Z7038,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4473 u42 42) u106 106),(R Z7794 u52 52),(R u15 Z719 15)⟩,⟨(R Z1736 u42 42),(R Z5430 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2459,(R Z6454 u94 94),Z2459,Z2459⟩,⟨Z3382,Z7193,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3718,(R Z7359 u94 94),(R u4 Z143 4)⟩,⟨(R u53 Z1027 53),(R (R Z5058 u87 87) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1968,(R (R Z5760 u42 42) u106 106),Z1968,Z1968⟩,⟨(R u117 Z2737 117),Z6760,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3878,(R Z7484 u52 52),(R u4 Z345 4)⟩,⟨(R u57 Z1253 57),(R Z5191 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2123 121),(R Z5870 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,Z6929,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z586 68),Z4282,Z7668,(R u68 Z586 68)⟩,⟨(R Z1498 u94 94),(R Z5312 u87 87),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2325,Z6250,Z2325,Z2325⟩,⟨Z3158,Z7086,Z3158,Z3158⟩⟩,⟨⟨Z811,(R (R Z4559 u42 42) u106 106),(R Z7846 u52 52),Z811⟩,⟨(R Z1791 u39 39),(R (R Z5478 u91 91) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u128 Z2490 128),Z6522,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3470,Z7224,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3756,Z7408,(R u68 Z163 68)⟩,⟨Z1088,Z5086,Z1088,Z1088⟩,⟨(R u103 Z2013 103),(R (R (R Z5776 u42 42) u106 106) u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2754 53),Z6803,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z387,Z4134,(R Z7522 u94 94),Z387⟩,⟨Z1313,(R (R Z5214 u87 87) u91 91),Z1313,Z1313⟩,⟨Z2216,Z6020,Z2216,Z2216⟩,⟨(R u121 Z2935 121),Z6956,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z644,Z4312,(R Z7703 u52 52),Z644⟩,⟨(R u15 Z1570 15),Z5356,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u78 Z2378 78),(R Z6312 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u128 Z3243 128),(R Z7131 u94 94),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z885,(R (R Z4582 u42 42) u106 106),Z885,Z885⟩,⟨(R u4 Z1833 4),(R (R Z5522 u42 42) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6580,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3543,Z7244,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R Z7252 u94 94),(R u1 Z8 1)⟩,⟨Z894,(R (R Z4588 u42 42) u106 106),Z894,Z894⟩,⟨(R u68 Z1854 68),(R (R Z5546 u42 42) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2598,(R Z6594 u52 52),Z2598,Z2598⟩⟩,⟨⟨(R u68 Z168 68),Z3762,(R Z7421 u52 52),(R u68 Z168 68)⟩,⟨Z1099,(R Z5101 u91 91),Z1099,Z1099⟩,⟨(R u103 Z2022 103),(R (R Z5781 u42 42) u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2759 53),Z6823,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4152 u42 42) u106 106),(R Z7528 u94 94),(R u1 Z405 1)⟩,⟨Z1329,(R (R Z5221 u87 87) u91 91),Z1329,Z1329⟩,⟨Z2223,Z6050,Z2223,Z2223⟩,⟨(R u121 Z2940 121),(R Z6972 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z682 78),(R (R (R Z4332 u42 42) u91 91) u106 106),Z7727,(R u78 Z682 78)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5376 u42 42) u106 106),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u78 Z2390 78),Z6328,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3263,Z7140,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3598,Z7283,(R u65 Z25 65)⟩,⟨Z938,(R Z4640 u124 124),Z938,Z938⟩,⟨(R u117 Z1905 117),Z5571,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2649,Z6664,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z213 65),Z3806,(R Z7447 u94 94),(R u65 Z213 65)⟩,⟨Z1135,(R (R Z5151 u42 42) u106 106),Z1135,Z1135⟩,⟨(R Z2052 u39 39),Z5801,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2807 53),Z6886,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4194 u87 87) u91 91),(R Z7588 u94 94),(R u78 Z472 78)⟩,⟨Z1394,(R (R (R Z5271 u42 42) u87 87) u106 106),Z1394,Z1394⟩,⟨Z2248,Z6146,Z2248,Z2248⟩,⟨(R (R Z2998 u106 106) u124 124),Z7006,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4366 u91 91),(R Z7763 u94 94),(R u15 Z708 15)⟩,⟨(R u65 Z1694 65),Z5402,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u103 Z2432 103),Z6402,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3352,Z7181,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R Z7310 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),Z4706,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1948,Z5686,Z1948,Z1948⟩,⟨(R u53 Z2721 53),Z6722,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z277,Z3860,Z7469,Z277⟩,⟨(R u96 Z1223 96),(R Z5169 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2071,(R Z5835 u124 124),Z2071,Z2071⟩,⟨(R (R Z2885 u52 52) u64 64),Z6914,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4248 u87 87),(R Z7645 u94 94),(R u4 Z557 4)⟩,⟨Z1470,(R Z5296 u87 87),Z1470,Z1470⟩,⟨Z2299,Z6212,Z2299,Z2299⟩,⟨(R (R Z3073 u52 52) u64 64),Z7050,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z724 15),Z4484,Z7812,(R u15 Z724 15)⟩,⟨(R Z1760 u106 106),(R (R (R Z5465 u42 42) u91 91) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2469,Z6477,Z2469,Z2469⟩,⟨Z3417,Z7199,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3727,(R Z7368 u52 52),(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),(R Z5071 u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1974,(R (R (R Z5765 u42 42) u106 106) u124 124),Z1974,Z1974⟩,⟨(R u117 Z2742 117),(R Z6783 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3883,Z7503,(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R Z5199 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨(R u57 Z2921 57),(R Z6936 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z595,Z4290,Z7679,Z595⟩,⟨Z1518,(R Z5326 u91 91),Z1518,Z1518⟩,⟨Z2344,Z6272,Z2344,Z2344⟩,⟨(R Z3182 u64 64),Z7104,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4564 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1797 103),(R Z5487 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u128 Z2496 128),(R Z6538 u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3491,Z7230,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3577,Z7259,(R u1 Z12 1)⟩,⟨Z901,Z4604,Z901,Z901⟩,⟨(R u68 Z1862 68),(R (R Z5550 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2602,Z6614,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z172 68),Z3778,Z7427,(R u68 Z172 68)⟩,⟨Z1105,Z5107,Z1105,Z1105⟩,⟨(R u103 Z2026 103),(R (R Z5785 u42 42) u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2763 53),(R Z6839 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4175,Z7558,(R u65 Z424 65)⟩,⟨(R Z1337 u94 94),(R (R Z5232 u87 87) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2228,Z6078,Z2228,Z2228⟩,⟨(R u121 Z2944 121),Z6978,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4340 u91 91),(R Z7736 u94 94),(R u78 Z689 78)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5380 u42 42) u106 106),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2402,Z6336,Z2402,Z2402⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7149,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3603,(R Z7288 u52 52),(R u65 Z29 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z4660,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5584 u124 124),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2665,Z6678,Z2665,Z2665⟩⟩,⟨⟨Z225,Z3828,(R (R Z7451 u52 52) u94 94),Z225⟩,⟨Z1155,(R (R Z5155 u42 42) u106 106),Z1155,Z1155⟩,⟨(R u103 Z2057 103),Z5809,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2819 53),Z6898,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z503,(R Z4218 u87 87),Z7600,Z503⟩,⟨Z1409,(R (R (R Z5275 u42 42) u87 87) u106 106),Z1409,Z1409⟩,⟨Z2261,Z6158,Z2261,Z2261⟩,⟨(R u57 Z3002 57),Z7024,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4384 u42 42) u106 106),Z7782,(R u15 Z712 15)⟩,⟨Z1706,Z5411,Z1706,Z1706⟩,⟨(R u103 Z2441 103),Z6418,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3359,Z7185,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3677,(R Z7333 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z4718,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1961,(R (R Z5753 u42 42) u106 106),Z1961,Z1961⟩,⟨(R u53 Z2726 53),Z6748,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3866,Z7475,(R Z304 u39 39)⟩,⟨Z1235,Z5176,Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z5846,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2898,Z6920,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z564 4),Z4258,(R Z7649 u94 94),(R u4 Z564 4)⟩,⟨Z1484,(R Z5303 u87 87),Z1484,Z1484⟩,⟨Z2313,Z6224,Z2313,Z2313⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7071,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z758,(R Z4504 u124 124),Z7833,Z758⟩,⟨(R Z1764 u106 106),(R (R (R (R Z5470 u42 42) u91 91) u106 106) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2478 u64 64),(R Z6486 u52 52),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3424,Z7212,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,Z7399,(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R (R Z5078 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2005 103),(R (R Z5769 u42 42) u106 106),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2747 117),Z6788,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3926,(R Z7512 u94 94),(R u68 Z367 68)⟩,⟨Z1290,(R Z5204 u87 87),Z1290,Z1290⟩,⟨Z2198,(R Z5990 u94 94),Z2198,Z2198⟩,⟨(R u57 Z2928 57),Z6941,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4300,(R Z7692 u94 94),(R u15 Z615 15)⟩,⟨Z1553,Z5332,Z1553,Z1553⟩,⟨Z2348,Z6284,Z2348,Z2348⟩,⟨(R Z3209 u94 94),Z7115,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4573 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1808 103),(R Z5498 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u128 Z2500 128),(R Z6552 u94 94),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3500,Z7234,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,(R Z7263 u52 52),(R u1 Z16 1)⟩,⟨Z911,Z4616,Z911,Z911⟩,⟨Z1871,Z5557,Z1871,Z1871⟩,⟨Z2611,Z6634,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z176 1),Z3784,Z7431,(R u1 Z176 1)⟩,⟨Z1121,Z5114,Z1121,Z1121⟩,⟨Z2030,Z5789,Z2030,Z2030⟩,⟨(R u117 Z2783 117),Z6853,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4180 u124 124),Z7575,(R u65 Z431 65)⟩,⟨Z1343,(R Z5250 u87 87),Z1343,Z1343⟩,⟨Z2234,Z6110,Z2234,Z2234⟩,⟨(R u57 Z2948 57),(R Z6992 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4350 u91 91),(R (R Z7746 u52 52) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5388,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u15 Z2408 15),Z6350,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3317,Z7164,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R Z7297 u94 94),(R u65 Z33 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z4675,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1925,(R (R Z5664 u42 42) u106 106),Z1925,Z1925⟩,⟨Z2704,Z6692,Z2704,Z2704⟩⟩,⟨⟨Z251,Z3833,Z7456,Z251⟩,⟨Z1192,Z5160,Z1192,Z1192⟩,⟨(R u103 Z2061 103),Z5817,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2843 117),Z6905,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4226 u87 87),Z7624,(R Z543 u91 91)⟩,⟨(R Z1420 u32 32),(R (R Z5282 u87 87) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2275,Z6174,Z2275,Z2275⟩,⟨(R u57 Z3012 57),Z7031,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4410 u124 124),Z7788,(R u15 Z716 15)⟩,⟨Z1724,(R Z5425 u91 91),Z1724,Z1724⟩,⟨Z2455,(R Z6442 u52 52),Z2455,Z2455⟩,⟨Z3376,Z7190,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,Z7350,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),Z4730,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1965,(R (R Z5757 u42 42) u106 106),Z1965,Z1965⟩,⟨(R u53 Z2732 53),Z6755,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3875,Z7480,(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),Z5186,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2102 57),Z5862,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2903 128),Z6926,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4276 u42 42) u106 106),Z7656,(R u68 Z580 68)⟩,⟨(R Z1495 u94 94),(R Z5309 u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2320,Z6238,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7077,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4556 u42 42) u106 106),(R Z7838 u52 52),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1788 u39 39),(R Z5474 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2485,Z6514,Z2485,Z2485⟩,⟨Z3463,Z7220,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,Z7403,(R u68 Z160 68)⟩,⟨Z1076,Z5082,Z1076,Z1076⟩,⟨(R u103 Z2010 103),(R (R Z5773 u42 42) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2751 117),Z6797,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4126,Z7518,(R u68 Z378 68)⟩,⟨Z1302,(R (R Z5210 u87 87) u91 91),Z1302,Z1302⟩,⟨Z2213,Z6010,Z2213,Z2213⟩,⟨(R u121 Z2932 121),Z6947,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4309,Z7699,(R u78 Z633 78)⟩,⟨(R u15 Z1567 15),Z5339,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2362,Z6302,Z2362,Z2362⟩,⟨(R Z3234 u64 64),Z7125,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z877,(R (R (R Z4578 u42 42) u106 106) u124 124),Z877,Z877⟩,⟨(R u4 Z1825 4),(R (R Z5506 u91 91) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6562 u52 52) u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3534,Z7239,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z7275,(R u65 Z21 65)⟩,⟨Z916,Z4632,Z916,Z916⟩,⟨(R u53 Z1888 53),Z5564,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2639,Z6656,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3792,Z7439,(R u65 Z206 65)⟩,⟨(R Z1126 u94 94),Z5134,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2046,Z5795,Z2046,Z2046⟩,⟨(R u117 Z2787 117),Z6874,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4186,Z7582,(R (R Z462 u14 14) u42 42)⟩,⟨Z1358,(R Z5257 u87 87),Z1358,Z1358⟩,⟨Z2239,Z6126,Z2239,Z2239⟩,⟨(R u57 Z2955 57),Z7001,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4358 u91 91) u124 124),(R Z7756 u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u1 Z1666 1),Z5393,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u15 Z2417 15),Z6370,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3337,Z7176,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3641,Z7302,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),Z4690,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R (R Z5668 u42 42) u106 106),Z1937,Z1937⟩,⟨Z2715,Z6717,Z2715,Z2715⟩⟩,⟨⟨Z264,Z3840,Z7462,Z264⟩,⟨(R Z1207 u32 32),Z5164,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2066 103),Z5827,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R (R Z2880 u52 52) u64 64),Z6910,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4240 u87 87),Z7640,(R u4 Z548 4)⟩,⟨Z1447,(R Z5288 u87 87),Z1447,Z1447⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6194 u94 94),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z3037 121),Z7042,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4474 u42 42) u106 106),Z7797,(R u15 Z720 15)⟩,⟨(R Z1738 u42 42),(R (R (R Z5444 u42 42) u91 91) u106 106),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2461,(R Z6455 u94 94),Z2461,Z2461⟩,⟨Z3384,Z7195,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3719,Z7364,(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R Z5059 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1970,(R (R Z5761 u42 42) u106 106),Z1970,Z1970⟩,⟨(R u117 Z2738 117),Z6761,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3879,(R Z7486 u52 52),(R u4 Z346 4)⟩,⟨(R u57 Z1254 57),Z5192,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2125 121),(R Z5872 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2914 57),(R Z6930 u52 52),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4283,Z7673,(R u68 Z587 68)⟩,⟨Z1499,(R Z5313 u91 91),Z1499,Z1499⟩,⟨Z2330,(R Z6254 u94 94),Z2330,Z2330⟩,⟨Z3178,Z7089,Z3178,Z3178⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4560 u42 42) u106 106),(R Z7849 u52 52),(R u1 Z814 1)⟩,⟨(R u103 Z1792 103),(R Z5479 u91 91),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2491,Z6524,Z2491,Z2491⟩,⟨Z3471,(R Z7225 u52 52),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3758,Z7411,(R u68 Z164 68)⟩,⟨Z1090,Z5087,Z1090,Z1090⟩,⟨(R u103 Z2014 103),(R (R Z5777 u42 42) u106 106),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2755 53),Z6809,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4143,(R Z7523 u94 94),(R u1 Z389 1)⟩,⟨Z1316,(R (R Z5215 u87 87) u91 91),Z1316,Z1316⟩,⟨Z2217,(R Z6022 u52 52),Z2217,Z2217⟩,⟨(R u121 Z2936 121),(R Z6961 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z645,(R Z4314 u91 91),Z7718,Z645⟩,⟨Z1571,Z5361,Z1571,Z1571⟩,⟨Z2382,Z6314,Z2382,Z2382⟩,⟨(R u128 Z3244 128),(R Z7132 u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z887,(R (R Z4584 u42 42) u106 106),Z887,Z887⟩,⟨(R u4 Z1836 4),(R (R Z5542 u42 42) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2560,Z6582,Z2560,Z2560⟩,⟨Z3546,Z7245,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37588 ok37588)
