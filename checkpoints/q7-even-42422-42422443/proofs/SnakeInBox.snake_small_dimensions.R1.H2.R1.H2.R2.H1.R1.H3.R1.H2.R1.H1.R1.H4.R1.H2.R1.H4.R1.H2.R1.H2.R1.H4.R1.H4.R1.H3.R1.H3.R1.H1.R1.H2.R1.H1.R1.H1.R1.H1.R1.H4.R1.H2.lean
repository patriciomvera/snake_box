import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s17120 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98964502642734) (lf 90117) (lf 90117)) (node (lf 12148170915) (lf 1022424878559035428) (lf 12148170915) (lf 12148170915)) (lf 123709890961617) (lf 3490145)) (node (node (lf 13624254603) (lf 16107044918) (lf 13624254603) (lf 13624254603)) (node (lf 8412670172895966150788) (lf 1859804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9224444023323630321834) (lf 125353251864620)) (node (node (lf 118207768879251) (lf 1008922873220038740) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781587041621250719886) (lf 6125057710773940551712) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8121131109) (lf 1080989263955099748)) (node (node (lf 1843361) (lf 1022413881966198798) (lf 1843361) (lf 1843361)) (lf 135804653084887) (lf 1720444884832141422) (lf 16912449564))) (node (node (node (lf 1335435) (lf 131949851967534) (lf 1335435) (lf 1335435)) (node (lf 1098979476296204436) (lf 124809335062566) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1876069) (lf 3359091)) (node (node (lf 927820697673220230) (lf 1117004865827602490) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 5973286983) (lf 7231844329804901122060) (lf 5973286983) (lf 5973286983)) (lf 7584211047) (lf 1105974)) (node (node (lf 12416393367) (lf 125359358771296) (lf 12416393367) (lf 12416393367)) (node (lf 123709085573321) (lf 8560036937906308562980) (lf 123709085573321) (lf 123709085573321)) (lf 16443416757) (lf 360476)) (node (node (lf 1368103) (lf 1130511268542185492) (lf 1368103) (lf 1368103)) (lf 103971162662587912732344344) (lf 3326223) (lf 131949851967516))) (node (node (node (lf 319495) (lf 123157382692916) (lf 319495) (lf 319495)) (node (lf 16711622809) (lf 1022431476971077688) (lf 16711622809) (lf 16711622809)) (lf 57731273498665) (lf 3408255)) (node (node (lf 11879456909) (lf 16107044922) (lf 11879456909) (lf 11879456909)) (node (lf 15638077641) (lf 84672327663636) (lf 15638077641) (lf 15638077641)) (lf 13577312605488510795824) (lf 136348368306234)) (node (node (lf 1946378253) (lf 9298240000213807661152) (lf 1946378253) (lf 1946378253)) (node (lf 8855446076609906933904) (lf 14765457464) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 66527500640313) (lf 475164)) (node (node (lf 3825606697) (lf 1022435872735952918) (lf 3825606697) (lf 3825606697)) (lf 9150593986187843240136) (lf 3457327) (lf 117653516009516))) (node (node (node (lf 1384581) (lf 9150666023434607001652) (lf 1384581) (lf 1384581)) (node (lf 12416589985) (lf 1044959921408114758) (lf 12416589985) (lf 12416589985)) (lf 9150666052579047833768) (lf 125353386082332)) (node (node (lf 7748434236364146507923) (lf 9150621000632472748108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130306960629901) (lf 7969714098252183502870) (lf 130306960629901) (lf 130306960629901)) (lf 2007267) (lf 1080981567373705302)) (node (node (lf 14966546583) (lf 1022418279878557708) (lf 14966546583) (lf 14966546583)) (lf 121510599237781) (lf 1121530463204868280) (lf 1035941170838618140)) (node (node (lf 3288703013) (lf 1022407286104293408) (lf 3288703013) (lf 3288703013)) (lf 123710025162959) (lf 3457359) (lf 16107044908)))) (node (node (node (node (lf 155659) (lf 123151745237038) (lf 155659) (lf 155659)) (node (lf 3825639461) (lf 1022435873675477028) (lf 3825639461) (lf 3825639461)) (lf 1013431976714764496) (lf 3424613)) (node (node (lf 7453250302387237781643) (lf 1026943867054456886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 98530627489893313900199942) (lf 2056414) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584194637) (lf 138547525812268)) (node (node (lf 1253401) (lf 9298276022413756923988) (lf 1253401) (lf 1253401)) (node (lf 1712209) (lf 91270202834976) (lf 1712209) (lf 1712209)) (lf 8389566517) (lf 1080990363466727526)) (node (node (lf 11476967587) (lf 1022435872199081998) (lf 11476967587) (lf 11476967587)) (lf 122609976533143) (lf 3211529) (lf 1080987063388209180))) (node (node (node (lf 1597603) (lf 1035926877187260468) (lf 1597603) (lf 1597603)) (node (lf 66524279136309) (lf 15235072038) (lf 66524279136309) (lf 66524279136309)) (lf 128108474179749) (lf 3408249)) (node (node (lf 3288473615) (lf 963886874261880890) (lf 3288473615) (lf 3288473615)) (node (lf 7047028805) (lf 90169349013516) (lf 7047028805) (lf 7047028805)) (lf 8523735143) (lf 131950321729590)) (node (node (lf 14563877013) (lf 15033417824) (lf 14563877013) (lf 14563877013)) (node (lf 132505178595473) (lf 14765293604) (lf 132505178595473) (lf 132505178595473)) (lf 8121147447) (lf 8456077340)) (node (node (lf 1035920284480454790) (lf 124809334915092) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 123709622509781) (lf 3162391) (lf 98959670804524))) (node (node (node (lf 1368199) (lf 136351522422836) (lf 1368199) (lf 1368199)) (node (lf 3959857181) (lf 1044959920468590648) (lf 3959857181) (lf 3959857181)) (lf 136904835916005) (lf 8925839388)) (node (node (lf 14027202705) (lf 1026943867054456890) (lf 14027202705) (lf 14027202705)) (node (lf 13758980291) (lf 87970862596116) (lf 13758980291) (lf 13758980291)) (lf 132506789224625) (lf 13690830855)) (node (node (lf 1946329101) (lf 1117018060370149476) (lf 1946329101) (lf 1946329101)) (node (lf 14430150867) (lf 999913479773749318) (lf 14430150867) (lf 14430150867)) (lf 136905775456473) (lf 927853678659469340)) (node (node (lf 11879653543) (lf 1044959918186889238) (lf 11879653543) (lf 11879653543)) (lf 9150593986187843141784) (lf 3277113) (lf 131948912001068))) (node (node (node (lf 1646737) (lf 123151745237046) (lf 1646737) (lf 1646737)) (node (lf 13356277955) (lf 124809335406672) (lf 13356277955) (lf 13356277955)) (lf 1941731) (lf 136347495137287)) (node (node (lf 83418980732527781374738436) (lf 125358150811726) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707854109071898132620) (lf 999913476552523798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023651) (lf 15301927012)) (node (node (lf 14966513807) (lf 1022435872064864268) (lf 14966513807) (lf 14966513807)) (lf 8117540287063797563540) (lf 2072827) (lf 14227767324)) (node (node (lf 26941189316623) (lf 1022424878290599968) (lf 26941189316623) (lf 26941189316623)) (lf 123160269340878) (lf 3342673) (lf 1026943867054456876)))) (node (node (node (node (lf 548883) (lf 13825065006) (lf 548883) (lf 548883)) (node (lf 101716973740197) (lf 15235055652) (lf 101716973740197) (lf 101716973740197)) (lf 1013431976446263456) (lf 3457387)) (node (node (lf 79174300680324) (lf 1117019159478976566) (lf 79174300680324) (lf 79174300680324)) (node (lf 118211393151171) (lf 5903624713299868942348) (lf 118211393151171) (lf 118211393151171)) (lf 8389501005) (lf 1089582)) (node (node (lf 5972893719) (lf 136353804124246) (lf 5972893719) (lf 5972893719)) (node (lf 62128917192781) (lf 7969876233336327274528) (lf 62128917192781) (lf 62128917192781)) (lf 16712114405) (lf 1135043454465704056)) (node (node (lf 1351717) (lf 1044959917650018318) (lf 1351717) (lf 1351717)) (lf 9076770979996205891734) (lf 3326217) (lf 1035953265466703900))) (node (node (node (lf 303109) (lf 1008905279020417076) (lf 303109) (lf 303109)) (node (lf 11511025036863824265240) (lf 124809335144496) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 57731273252903) (lf 3219847)) (node (node (lf 5435957261) (lf 116556688949306) (lf 5435957261) (lf 5435957261)) (node (lf 13490512069) (lf 118756651761676) (lf 13490512069) (lf 13490512069)) (lf 8523735087) (lf 9060728886)) (node (node (lf 7969822190145161576596) (lf 136354877866086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 123709085556881) (lf 107763951239216) (lf 123709085556881) (lf 123709085556881)) (lf 7986798679) (lf 98959670804508)) (node (node (lf 1384489) (lf 16845537300) (lf 1384489) (lf 1384489)) (lf 123709622509721) (lf 3326231) (lf 1026919677798285356))) (node (node (node (lf 335897) (lf 8486529193584326639668) (lf 335897) (lf 335897)) (node (lf 8389091357) (lf 1022431477776384068) (lf 8389091357) (lf 8389091357)) (lf 132506789388489) (lf 9060139036)) (node (node (lf 1812127763) (lf 1135039055815114810) (lf 1812127763) (lf 1812127763)) (node (lf 12249124497688531386436) (lf 999900282278576148) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1085498367919390896) (lf 13825531982)) (node (node (lf 14966595739) (lf 1135033558391292006) (lf 14966595739) (lf 14966595739)) (node (lf 14430134419) (lf 14765654096) (lf 14430134419) (lf 14430134419)) (lf 136905641238713) (lf 1035940071326973980)) (node (node (lf 12416524453) (lf 1022418280818081818) (lf 12416524453) (lf 12416524453)) (lf 139103322218701) (lf 3350935) (lf 13690830892))) (node (node (node (lf 7379454317793767374980) (lf 113258154016822) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1613893) (lf 16846028880) (lf 1613893) (lf 1613893)) (lf 1958115) (lf 9060728860)) (node (node (lf 810731505810817156) (lf 1117005965742243918) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 44535523106831) (lf 87971265249306) (lf 44535523106831) (lf 44535523106831)) (lf 2056403) (lf 1089662)) (node (node (lf 1318945) (lf 15234859020) (lf 1318945) (lf 1318945)) (lf 9003002018649834291348) (lf 139105000128748) (lf 1008923970718318620)) (node (node (lf 62125695688749) (lf 124809335013408) (lf 62125695688749) (lf 62125695688749)) (lf 193520556769312) (lf 3473751) (lf 125352782102572)))) (node (node (node (node (lf 1204359) (lf 16643981358) (lf 1204359) (lf 1204359)) (node (lf 1098979476296319140) (lf 1022424878693253158) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1876195) (lf 3408241)) (node (node (lf 1171471) (lf 138546921832502) (lf 1171471) (lf 1171471)) (node (lf 8486466157489704943750) (lf 999880490532110348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980484325) (lf 1026919680013271092)) (node (node (lf 3825475609) (lf 9150666042126304673878) (lf 3825475609) (lf 3825475609)) (node (lf 101553901350691461298454544) (lf 114359947362336) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16980549845) (lf 3624239132)) (node (node (lf 1026913085091496068) (lf 1022401787740766228) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 53332287348821) (lf 3162383) (lf 1117019159478976540))) (node (node (node (lf 1351813) (lf 113261777895476) (lf 1351813) (lf 1351813)) (node (lf 16711622837) (lf 15235153968) (lf 16711622837) (lf 16711622837)) (lf 9076870068535266394278) (lf 3441021)) (node (node (lf 9731956877) (lf 1135024762163740730) (lf 9731956877) (lf 9731956877)) (node (lf 14027399365) (lf 96766553096206) (lf 14027399365) (lf 14027399365)) (lf 1974385) (lf 1105978)) (node (node (lf 18143888236557) (lf 138555109113976) (lf 18143888236557) (lf 18143888236557)) (node (lf 8855446076609906966728) (lf 14899609648) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16577781975) (lf 1035926877187244060)) (node (node (lf 7046766631) (lf 1022408384944848918) (lf 7046766631) (lf 7046766631)) (lf 136903762026697) (lf 3277089) (lf 442412))) (node (node (node (lf 1384583) (lf 1026919679543509044) (lf 1384583) (lf 1384583)) (node (lf 8388976669) (lf 16845930564) (lf 8388976669) (lf 8388976669)) (lf 9150666052579048063176) (lf 116557292929052)) (node (node (lf 14161191059) (lf 136353133035596) (lf 14161191059) (lf 14161191059)) (node (lf 121510062301381) (lf 999913476418306068) (lf 121510062301381) (lf 121510062301381)) (lf 679987) (lf 1026937269984591877)) (node (node (lf 1319055) (lf 1022401787203895308) (lf 1319055) (lf 1319055)) (node (lf 12544308436063486623812) (lf 1818844) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1121531563521933496) (lf 963883575726948380)) (node (node (lf 15637881001) (lf 124809334964250) (lf 15637881001) (lf 15637881001)) (lf 138553499295956) (lf 3260743) (lf 14362001452))) (node (node (node (lf 1812062219) (lf 1117010363385823286) (lf 1812062219) (lf 1812062219)) (node (lf 125908377247941) (lf 14496325720) (lf 125908377247941) (lf 125908377247941)) (lf 1859787) (lf 8925954092)) (node (node (lf 10256632912558071889926) (lf 136353669906516) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 122609573945487) (lf 114359544709146) (lf 122609573945487) (lf 122609573945487)) (lf 1728691) (lf 1035951068658057312)) (node (node (lf 1319065) (lf 1022401787338113038) (lf 1319065) (lf 1319065)) (lf 12618104419557713788998) (lf 1720444884832141422) (lf 15301640220)) (node (node (lf 131953274978448) (lf 15235022880) (lf 131953274978448) (lf 131953274978448)) (lf 123710025212065) (lf 3277145) (lf 131949851967532))))) (node (node (node (node (node (lf 548869) (lf 442414) (lf 548869) (lf 548869)) (node (lf 12148170899) (lf 1130511269615927332) (lf 12148170899) (lf 12148170899)) (lf 123709890961569) (lf 3514795)) (node (node (lf 10403045515) (lf 16643981366) (lf 10403045515) (lf 10403045515)) (node (lf 8412670172896167501956) (lf 2056412) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1941613) (lf 131950321729580)) (node (node (lf 14429659287) (lf 8855464092651374805076) (lf 14429659287) (lf 14429659287)) (node (lf 8781650092566125297806) (lf 6493992592248802672672) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8121131093) (lf 1117018059967332357)) (node (node (lf 15100813465) (lf 1022418280012775438) (lf 15100813465) (lf 15100813465)) (lf 135804250415303) (lf 3416479) (lf 1032220))) (node (node (node (lf 1597579) (lf 1135043453861691438) (lf 1597579) (lf 1597579)) (node (lf 31339772698647) (lf 124809469280294) (lf 31339772698647) (lf 31339772698647)) (lf 57731139018789) (lf 3424627)) (node (node (lf 1187857) (lf 13825065018) (lf 1187857) (lf 1187857)) (node (lf 7047028807) (lf 990879888347234316) (lf 7047028807) (lf 7047028807)) (lf 8523751535) (lf 125353251864630)) (node (node (lf 14563877015) (lf 131956428636256) (lf 14563877015) (lf 14563877015)) (node (lf 132505178595529) (lf 96768029491236) (lf 132505178595529) (lf 132505178595529)) (lf 2023543) (lf 125351036813340)) (node (node (lf 56628540203047) (lf 1022425976996937748) (lf 56628540203047) (lf 56628540203047)) (lf 103972048106303450790821912) (lf 3195157) (lf 1135043453861691420))) (node (node (node (lf 581639) (lf 125356405981236) (lf 581639) (lf 581639)) (node (lf 1116994424494424216) (lf 1022435875017654328) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 66528037642343) (lf 3441023)) (node (node (lf 14026940557) (lf 16643981370) (lf 14026940557) (lf 14026940557)) (node (lf 15638143177) (lf 7231844334202947633172) (lf 15638143177) (lf 15638143177)) (lf 132507192074417) (lf 138547391594554)) (node (node (lf 18143888187405) (lf 1117015861346893920) (lf 18143888187405) (lf 18143888187405)) (node (lf 8855446076609772716176) (lf 1044957171689521208) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 13872496543863466164312) (lf 131948912001052)) (node (node (lf 7046832169) (lf 124809334931478) (lf 7046832169) (lf 7046832169)) (lf 8265118743802991411352) (lf 3309873) (lf 475180))) (node (node (node (lf 1646725) (lf 1080962875072053300) (lf 1646725) (lf 1646725)) (node (lf 12349472928) (lf 15235334214) (lf 12349472928) (lf 12349472928)) (lf 9150666052578913616040) (lf 126452897726492)) (node (node (lf 1220629) (lf 1117004866230616140) (lf 1220629) (lf 1220629)) (node (lf 8707854109071898132676) (lf 87970996813846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007251) (lf 1117010363385823237)) (node (node (lf 1269903) (lf 1130511268005314572) (lf 1269903) (lf 1269903)) (lf 119311307415701) (lf 1024123) (lf 1080977167783411740)) (node (node (lf 26941055082509) (lf 1022408385615937568) (lf 26941055082509) (lf 26941055082509)) (lf 15101321431) (lf 3178833) (lf 16643981356)))) (node (node (node (node (lf 286731) (lf 138546787074094) (lf 286731) (lf 286731)) (node (lf 3825639445) (lf 124809335046180) (lf 3825639445) (lf 3825639445)) (lf 8302034753247350751392) (lf 3457381)) (node (node (lf 1155085) (lf 1035953265466703926) (lf 1155085) (lf 1155085)) (node (lf 98531217785703672605851654) (lf 15571116136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584194605) (lf 9060728876)) (node (node (lf 1677910037) (lf 1117009264277127252) (lf 1677910037) (lf 1677910037)) (node (lf 53331750412365) (lf 96767761055776) (lf 53331750412365) (lf 53331750412365)) (lf 7852564565) (lf 1117019159478976517)) (node (node (lf 12013838499) (lf 124809334865934) (lf 12013838499) (lf 12013838499)) (lf 9076798002144061571270) (lf 3227913) (lf 1117015860944044060))) (node (node (node (lf 7158066364012550996100) (lf 98964502659124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 66524279136297) (lf 16845684774) (lf 66524279136297) (lf 66524279136297)) (lf 9003074085041039229124) (lf 3424633)) (node (node (lf 5435957263) (lf 14227767354) (lf 5435957263) (lf 5435957263)) (node (lf 5973352521) (lf 96766418878476) (lf 5973352521) (lf 5973352521)) (lf 7449927759) (lf 138547391594550)) (node (node (lf 12416458905) (lf 136354743648356) (lf 12416458905) (lf 12416458905)) (node (lf 123709085556937) (lf 999913477626265638) (lf 123709085556937) (lf 123709085556937)) (lf 8523800679) (lf 98959536537628)) (node (node (lf 1035920284480454790) (lf 124809469132820) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 136903762043093) (lf 3227927) (lf 98959939239980))) (node (node (node (lf 1630343) (lf 138550545711156) (lf 1630343) (lf 1630343)) (node (lf 8389091381) (lf 15235219512) (lf 8389091381) (lf 8389091381)) (lf 136905372803303) (lf 9060057116)) (node (node (lf 1204243) (lf 1035951066443415610) (lf 1204243) (lf 1204243)) (node (lf 13758980235) (lf 8560027921910960783380) (lf 13758980235) (lf 13758980235)) (lf 1085498367919587536) (lf 13691314252)) (node (node (lf 10805797015) (lf 1135032458879664228) (lf 10805797015) (lf 10805797015)) (node (lf 14295916739) (lf 14765572166) (lf 14295916739) (lf 14295916739)) (lf 136905775456441) (lf 963882476215304220)) (node (node (lf 12416524455) (lf 15234940950) (lf 12416524455) (lf 12416524455)) (lf 9150593986187708924056) (lf 3309881) (lf 136347495383084))) (node (node (node (lf 1384601) (lf 13690830902) (lf 1384601) (lf 1384601)) (node (lf 13624713411) (lf 124809469624400) (lf 13624713411) (lf 13624713411)) (lf 2056429) (lf 136348502523932)) (node (node (lf 83418980840616371656237060) (lf 131955220676686) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8707854107422429315212) (lf 14765178902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023635) (lf 15436144742)) (node (node (lf 1826967) (lf 124809334849548) (lf 1826967) (lf 1826967)) (lf 9003002018649834406036) (lf 2072701) (lf 1080980466318344220)) (node (node (lf 11142328842871013457958) (lf 1022425977802244128) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 1843297) (lf 3375445) (lf 1080987063388209196)))) (node (node (node (node (lf 1138821) (lf 113258154016814) (lf 1138821) (lf 1138821)) (node (lf 101716973740181) (lf 16845668388) (lf 101716973740181) (lf 101716973740181)) (lf 1013430876934635680) (lf 3506539)) (node (node (lf 918813498284261508) (lf 126452293746742) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 127008023109831) (lf 6493920523659648335884) (lf 127008023109831) (lf 127008023109831)) (lf 16175177957) (lf 9060728878)) (node (node (lf 2214797333) (lf 14362329174) (lf 2214797333) (lf 2214797333)) (node (lf 62128917192777) (lf 107762877497376) (lf 62128917192777) (lf 62128917192777)) (lf 16712114389) (lf 1135043454599921784)) (node (node (lf 55528357437477) (lf 15234875406) (lf 55528357437477) (lf 55528357437477)) (lf 9076798002144061472918) (lf 3195149) (lf 1080989262411497500))) (node (node (node (lf 565253) (lf 1026919677798334516) (lf 565253) (lf 565253)) (node (lf 11511308765289750265880) (lf 124809469362224) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 108203214782563847118798918) (lf 3375485)) (node (node (lf 3288604689) (lf 14362001466) (lf 3288604689) (lf 3288604689)) (node (lf 14027399367) (lf 14765096972) (lf 14027399367) (lf 14027399367)) (lf 16175194343) (lf 112159112134714)) (node (node (lf 1270030489893355530) (lf 15436071014) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 132505178579089) (lf 108863462883376) (lf 132505178579089) (lf 132505178579089)) (lf 7986798647) (lf 98959939239964)) (node (node (lf 2751782949) (lf 1022401787874983958) (lf 2751782949) (lf 2751782949)) (lf 136903762043081) (lf 3195163) (lf 1116991671687872556))) (node (node (node (lf 79791760605869320014184452) (lf 8855464075059188760628) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3557138461) (lf 124809335308356) (lf 3557138461) (lf 3557138461)) (lf 132506789388457) (lf 9060171804)) (node (node (lf 10134659219) (lf 138546921832506) (lf 10134659219) (lf 10134659219)) (node (lf 12249124497688531386380) (lf 101165002326036) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1085498367650955440) (lf 1026933971449659397)) (node (node (lf 10805764239) (lf 1022395190134030348) (lf 10805764239) (lf 10805764239)) (node (lf 1744981) (lf 14899871824) (lf 1744981) (lf 1744981)) (lf 136905641107641) (lf 1080976068271767580)) (node (node (lf 15637749925) (lf 1022425977399590938) (lf 15637749925) (lf 15637749925)) (lf 139103053717709) (lf 3342661) (lf 1135020364117164076))) (node (node (node (lf 1138699) (lf 14227767350) (lf 1138699) (lf 1138699)) (node (lf 55531042086981) (lf 124809335472216) (lf 55531042086981) (lf 55531042086981)) (lf 2056431) (lf 8925855788)) (node (node (lf 954846693886673028) (lf 8855401042256591503444) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12322920481182758551622) (lf 90170288537626) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2056371) (lf 1106046)) (node (node (lf 1297054836503805968) (lf 16845471756) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 1761367) (lf 139105000128732) (lf 1035945568885194780)) (node (node (lf 11216124826914795094032) (lf 138003474546720) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 193520556703776) (lf 3178841) (lf 1080990361923141676)))) (node (node (node (node (lf 1335431) (lf 1032238) (lf 1335431) (lf 1335431)) (node (lf 1098979476296319124) (lf 1022425978204897318) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1892579) (lf 3441009)) (node (node (lf 9961448974183116652550) (lf 954875276826345530) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1646665) (lf 81373255860236) (lf 1646665) (lf 1646665)) (lf 15906676941) (lf 1035926879268028468)) (node (node (lf 5972959257) (lf 9298276023513268551766) (lf 5972959257) (lf 5972959257)) (node (lf 101553901350691461164236816) (lf 118757993938976) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16980549813) (lf 3892674588)) (node (node (lf 8412526037914533249156) (lf 1022405086275698708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 66526426882133) (lf 3211535) (lf 126452293746716))) (node (node (node (lf 1613957) (lf 116560312827956) (lf 1613957) (lf 1613957)) (node (lf 136901614280873) (lf 16845766704) (lf 136901614280873) (lf 136901614280873)) (lf 1908841) (lf 3473789)) (node (node (lf 11879456911) (lf 15033172026) (lf 11879456911) (lf 11879456911)) (node (lf 14564270277) (lf 14765113358) (lf 14564270277) (lf 14564270277)) (lf 62129454063665) (lf 125353251864634)) (node (node (lf 2214830107) (lf 16644030584) (lf 2214830107) (lf 2214830107)) (node (lf 8265082710607389065360) (lf 999913478834225208) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 136356019618006) (lf 1116991671687872540)) (node (node (lf 3288670245) (lf 1022418280549646358) (lf 3288670245) (lf 3288670245)) (lf 136903762026649) (lf 3227943) (lf 8456159276))) (node (node (node (lf 1646727) (lf 8855473082258443518004) (lf 1646727) (lf 1646727)) (node (lf 1515697) (lf 1022431477910601798) (lf 1515697) (lf 1515697)) (lf 9150666052579048063144) (lf 117656804573212)) (node (node (lf 10403111059) (lf 13691240524) (lf 10403111059) (lf 10403111059)) (node (lf 114912724033677) (lf 114359142055956) (lf 114912724033677) (lf 114912724033677)) (lf 111830139851395718072385586) (lf 1008923973335646294)) (node (node (lf 14966595727) (lf 1022405085738827788) (lf 14966595727) (lf 14966595727)) (lf 12544308436063486623764) (lf 1121531563521802424) (lf 13825064988)) (node (node (lf 3959791659) (lf 138003474497562) (lf 3959791659) (lf 3959791659)) (lf 138553499295948) (lf 3342663) (lf 15033172012))) (node (node (node (lf 9597722763) (lf 1135024762163740726) (lf 9597722763) (lf 9597722763)) (node (lf 7822338331541218279556) (lf 15235481688) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1859755) (lf 9060171820)) (node (node (lf 10256777027746147745798) (lf 138552693194836) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 122609439662223) (lf 118757591285786) (lf 122609439662223) (lf 122609439662223)) (lf 9224480056518695862450) (lf 1035953267547095140)) (node (node (lf 15100813465) (lf 1022405085873045518) (lf 15100813465) (lf 15100813465)) (lf 122610110882003) (lf 1720444884832141422) (lf 15435874332)) (node (node (lf 3691421747) (lf 16845635616) (lf 3691421747) (lf 3691421747)) (lf 123710025179345) (lf 3342681) (lf 138546921832492))))) (node (node (node (node (node (lf 90119) (lf 138546787041326) (lf 90119) (lf 90119)) (node (lf 98968060313746) (lf 1022425978070679588) (lf 98968060313746) (lf 98968060313746)) (lf 123709890896033) (lf 3375461)) (node (node (lf 11476885643) (lf 16912449590) (lf 11476885643) (lf 11476885643)) (node (lf 1630279) (lf 127558584352872) (lf 1630279) (lf 1630279)) (lf 7584194661) (lf 136348368306220)) (node (node (lf 14429642899) (lf 8855473099850629562452) (lf 14429642899) (lf 14429642899)) (node (lf 8781650092566125265038) (lf 7231862355198526914592) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389566565) (lf 1117018059967332359)) (node (node (lf 15100813457) (lf 1022425976594284558) (lf 15100813457) (lf 15100813457)) (lf 122609976631495) (lf 3514795) (lf 1026943867054456860))) (node (node (node (lf 1335443) (lf 138546921832494) (lf 1335443) (lf 1335443)) (node (lf 11437512781245968695334) (lf 138003608813606) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 107598678076773038304280644) (lf 3473779)) (node (node (lf 1140973581) (lf 1135020364117164090) (lf 1140973581) (lf 1140973581)) (node (lf 5436416069) (lf 87970325725196) (lf 5436416069) (lf 5436416069)) (lf 7584211023) (lf 126452763508790)) (node (node (lf 10805780629) (lf 136354475212896) (lf 10805780629) (lf 10805780629)) (node (lf 132506252353743) (lf 101166076067876) (lf 132506252353743) (lf 132506252353743)) (lf 8523817079) (lf 131948911886364)) (node (node (lf 88858040197222780681601030) (lf 1022431474555158548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103972048137830297584074776) (lf 3227925) (lf 138546921832476))) (node (node (node (lf 1171591) (lf 126455917625396) (lf 1171591) (lf 1171591)) (node (lf 11585104749883086422042) (lf 124809469427768) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 66527500754985) (lf 3473791)) (node (node (lf 11879587985) (lf 16912449594) (lf 11879587985) (lf 11879587985)) (node (lf 5302231115) (lf 7674566191972782178324) (lf 5302231115) (lf 5302231115)) (lf 132507191877809) (lf 138547525812282)) (node (node (lf 2214830101) (lf 1035953267077333092) (lf 2214830101) (lf 2214830101)) (node (lf 1728595) (lf 14899675192) (lf 1728595) (lf 1728595)) (lf 13872496543863466164280) (lf 138546787074076)) (node (node (lf 7046897705) (lf 124809469149206) (lf 7046897705) (lf 7046897705)) (lf 9150593986187843240088) (lf 3424567) (lf 123151745237036))) (node (node (node (lf 1253521) (lf 1135006070600597556) (lf 1253521) (lf 1253521)) (node (lf 4765294659) (lf 16845946950) (lf 4765294659) (lf 4765294659)) (lf 109412288176133264657432618) (lf 131950321729564)) (node (node (lf 46732801187861) (lf 8412679181188222074958) (lf 46732801187861) (lf 46732801187861)) (node (lf 8117504253868195217548) (lf 96767089967126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007219) (lf 1117010364392734806)) (node (node (lf 14966546575) (lf 1022425976460066828) (lf 14966546575) (lf 14966546575)) (lf 121510330671253) (lf 1040507) (lf 1117005965339246620)) (node (node (lf 3288702989) (lf 1022413883174158368) (lf 3288702989) (lf 3288702989)) (lf 15101321423) (lf 3244369) (lf 16912449580)))) (node (node (node (node (lf 548875) (lf 8456192046) (lf 548875) (lf 548875)) (node (lf 31339638464533) (lf 124809469263908) (lf 31339638464533) (lf 31339638464533)) (lf 1013431976714764448) (lf 3424615)) (node (node (lf 42334217805837) (lf 1117018059967332406) (lf 42334217805837) (lf 42334217805837)) (node (lf 98531217821732469624815622) (lf 78074720927756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8389501029) (lf 9060139054)) (node (node (lf 2214797335) (lf 123159664394326) (lf 2214797335) (lf 2214797335)) (node (lf 62127843434573) (lf 101165807632416) (lf 62127843434573) (lf 62127843434573)) (lf 7852564533) (lf 1117019159478976519)) (node (node (lf 12013887651) (lf 124809469083662) (lf 12013887651) (lf 12013887651)) (lf 8191327264458147414166) (lf 3260681) (lf 1135030259721961500))) (node (node (node (lf 106501) (lf 918833285130829876) (lf 106501) (lf 106501)) (node (lf 66524279136281) (lf 1022425978875985968) (lf 66524279136281) (lf 66524279136281)) (lf 9003074085041039229092) (lf 3449251)) (node (node (lf 2214731789) (lf 1008922871206674490) (lf 2214731789) (lf 2214731789)) (node (lf 7047094345) (lf 101164465455116) (lf 7047094345) (lf 7047094345)) (lf 7449927727) (lf 138547525812278)) (node (node (lf 14563942553) (lf 138553766936676) (lf 14563942553) (lf 14563942553)) (node (lf 132505178579145) (lf 14765309990) (lf 132505178579145) (lf 132505178579145)) (lf 8523800663) (lf 113254932529180)) (node (node (lf 126455112851590) (lf 1044959918052671508) (lf 126455112851590) (lf 126455112851590)) (lf 123709622509769) (lf 3277079) (lf 12080021548))) (node (node (node (lf 204817) (lf 12080627764) (lf 204817) (lf 204817)) (node (lf 3959791645) (lf 16845832248) (lf 3959791645) (lf 3959791645)) (lf 132506789404841) (lf 98964972404764)) (node (node (lf 1543675923) (lf 1135030259721961530) (lf 1543675923) (lf 1543675923)) (node (lf 1679437) (lf 90169885884436) (lf 1679437) (lf 1679437)) (lf 1085498367919587504) (lf 1026932871938015237)) (node (node (lf 10805797007) (lf 1080990362862747750) (lf 10805797007) (lf 10805797007)) (node (lf 14295916691) (lf 14899789894) (lf 14295916691) (lf 14295916691)) (lf 136905775325369) (lf 13690830876)) (node (node (lf 15637749927) (lf 16845553686) (lf 15637749927) (lf 15637749927)) (lf 123709890928845) (lf 3391803) (lf 138546787074092))) (node (node (node (lf 1646745) (lf 112158642372662) (lf 1646745) (lf 1646745)) (node (lf 14161600707) (lf 1044959922079203408) (lf 14161600707) (lf 14161600707)) (lf 1941707) (lf 138547391594524)) (node (node (lf 117110136283283) (lf 136353267253326) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707854109071898083468) (lf 14899396630) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023603) (lf 16107233392)) (node (node (lf 1826959) (lf 124809469067276) (lf 1826959) (lf 1826959)) (lf 9002984002601856041108) (lf 1711436586065756268) (lf 1117009263874179100)) (node (node (lf 11142328842871013457934) (lf 1022431475360464928) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 53332287299617) (lf 3424597) (lf 1135030259721961516)))) (node (node (node (node (lf 1204357) (lf 14227767342) (lf 1204357) (lf 1204357)) (node (lf 101716973625493) (lf 1022413883576811558) (lf 101716973625493) (lf 101716973625493)) (lf 827491) (lf 3285391)) (node (node (lf 112159649513604) (lf 131949851967542) (lf 112159649513604) (lf 112159649513604)) (node (lf 8486430125394151096454) (lf 7231790286609372577804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980517101) (lf 98964972421172)) (node (node (lf 3825410069) (lf 8486529212276024311894) (lf 3825410069) (lf 3825410069)) (node (lf 101553310987325458780586000) (lf 7969930276531855818784) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16712114357) (lf 138547525828732)) (node (node (lf 55528894341157) (lf 16845488142) (lf 55528894341157) (lf 55528894341157)) (lf 9076798001593970114710) (lf 3244301) (lf 1117018059967332380))) (node (node (node (lf 1155205) (lf 98964502691892) (lf 1155205) (lf 1155205)) (node (lf 12416622761) (lf 138003608895536) (lf 12416622761) (lf 12416622761)) (lf 108203214782563847118798886) (lf 3391869)) (node (node (lf 5436088337) (lf 1008923970718318650) (lf 5436088337) (lf 5436088337)) (node (lf 14564270279) (lf 14899314700) (lf 14564270279) (lf 14564270279)) (lf 16175194319) (lf 112155286781959)) (node (node (lf 10403070090) (lf 136355548954736) (lf 10403070090) (lf 10403070090)) (node (lf 132506252353737) (lf 114361021104176) (lf 132506252353737) (lf 132506252353737)) (lf 16712130791) (lf 12080021532)) (node (node (lf 3288670247) (lf 1022405086409916438) (lf 3288670247) (lf 3288670247)) (lf 136903762043033) (lf 3211553) (lf 98964502642732))) (node (node (node (lf 1187975) (lf 9150611980239078457396) (lf 1187975) (lf 1187975)) (node (lf 8389042221) (lf 1044959921273897028) (lf 8389042221) (lf 8389042221)) (lf 136905372803273) (lf 112159246352412)) (node (node (lf 10403094675) (lf 8486466156383682871372) (lf 10403094675) (lf 10403094675)) (node (lf 121509793849541) (lf 999906879348441108) (lf 121509793849541) (lf 121509793849541)) (lf 1085497268139327664) (lf 14228168788)) (node (node (lf 1319063) (lf 1022398488668962828) (lf 1319063) (lf 1319063)) (node (lf 48933972369477) (lf 14765719640) (lf 48933972369477) (lf 48933972369477)) (lf 136904835801273) (lf 112158642372636)) (node (node (lf 12416589993) (lf 1022431474957811738) (lf 12416589993) (lf 12416589993)) (lf 1135030266232471756) (lf 3162439) (lf 14227767340))) (node (node (node (lf 1006739467) (lf 1008922871206674486) (lf 1006739467) (lf 1006739467)) (node (lf 97926090784102505085681668) (lf 124809469689944) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958091) (lf 98964972404780)) (node (node (lf 954862087049461892) (lf 9298122900026426048596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 122609573945543) (lf 96767358402586) (lf 122609573945543) (lf 122609573945543)) (lf 1859795) (lf 1026943867054456837)) (node (node (lf 10625756950164750401552) (lf 1022398488803180558) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 65426915254343) (lf 139105000063196) (lf 1117010363385823260)) (node (node (lf 16174686377) (lf 124809469231136) (lf 16174686377) (lf 16174686377)) (lf 123710025212121) (lf 3211609) (lf 126452293746732)))) (node (node (node (node (lf 1597575) (lf 125352782102574) (lf 1597575) (lf 1597575)) (node (lf 9002839869819446395028) (lf 1022431475763118118) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1859779) (lf 3457393)) (node (node (lf 9961593089371192508422) (lf 13690830906) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4899528773) (lf 990876589812301836) (lf 4899528773) (lf 4899528773)) (lf 16980484301) (lf 1080962875541815348)) (node (node (lf 5973155865) (lf 1117010363788755030) (lf 5973155865) (lf 5973155865)) (node (lf 123709085573325) (lf 14765260832) (lf 123709085573325) (lf 123709085573325)) (lf 16443547861) (lf 113254932512796)) (node (node (lf 1026919682161262724) (lf 1022407285298987028) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 66526963769431) (lf 3244303) (lf 1117024657037197340))) (node (node (node (lf 122887) (lf 117659824472116) (lf 122887) (lf 122887)) (node (lf 136901614280857) (lf 1022424879901212728) (lf 136901614280857) (lf 136901614280857)) (lf 62129454243941) (lf 3359103)) (node (node (lf 14026940559) (lf 15301640250) (lf 14026940559) (lf 14026940559)) (node (lf 15638012101) (lf 14899331086) (lf 15638012101) (lf 15638012101)) (lf 13577312605488510992464) (lf 125353386082362)) (node (node (lf 15944730714125) (lf 16912466044) (lf 15944730714125) (lf 15944730714125)) (node (lf 8855378520966094717072) (lf 114361557975096) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2039929) (lf 442396)) (node (node (lf 3825541157) (lf 1022425977131155478) (lf 3825541157) (lf 3825541157)) (lf 136904298930377) (lf 3260711) (lf 113254932627500))) (node (node (node (lf 1187973) (lf 9150620987438333214772) (lf 1187973) (lf 1187973)) (node (lf 1515681) (lf 1022435875957178438) (lf 1515681) (lf 1515681)) (lf 8855486620552901755048) (lf 1105948)) (node (node (lf 12013756563) (lf 8486529206778466173004) (lf 12013756563) (lf 12013756563)) (node (lf 121510062301325) (lf 14765162516) (lf 121510062301325) (lf 121510062301325)) (lf 2023669) (lf 1026938371845161046)) (node (node (lf 1826977) (lf 1022407284762116108) (lf 1826977) (lf 1826977)) (lf 121510599237843) (lf 9187586568371679461560) (lf 1008919572671741980)) (node (node (lf 3959808043) (lf 1044959918455324698) (lf 3959808043) (lf 3959808043)) (lf 138553297895628) (lf 3457357) (lf 15301640236))) (node (node (node (lf 10403029131) (lf 15033172022) (lf 10403029131) (lf 10403029131)) (node (lf 8412634141899923931268) (lf 16846094424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056395) (lf 112159112134700)) (node (node (lf 84023517546404981246148614) (lf 14228111444) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8781650092566125297862) (lf 14765211674) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2007157) (lf 1035953267681312868)) (node (node (lf 1319057) (lf 1022407284896333838) (lf 1319057) (lf 1319057)) (lf 119311441748119) (lf 210015244730486) (lf 16107044892)) (node (node (lf 3959857203) (lf 1022408385884373028) (lf 3959857203) (lf 3959857203)) (lf 123710025179297) (lf 3318163) (lf 12080021550))))) (node (node (node (node (node (lf 155655) (lf 475182) (lf 155655) (lf 155655)) (node (lf 1482805) (lf 1022431475628900388) (lf 1482805) (lf 1482805)) (lf 123709622460577) (lf 3391845)) (node (node (lf 13624369291) (lf 1032246) (lf 13624369291) (lf 13624369291)) (node (lf 56630687948871) (lf 1859806) (lf 56630687948871) (lf 56630687948871)) (lf 8389533805) (lf 138547391594540)) (node (node (lf 963853893275631750) (lf 9150666041026793046100) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8781650092016033906830) (lf 6494001599448057430048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389566549) (lf 1135032459483644004)) (node (node (lf 11208532131) (lf 1022431474152505358) (lf 11208532131) (lf 11208532131)) (lf 135804653068487) (lf 3178761) (lf 1035951066443415580))) (node (node (node (lf 1597587) (lf 12080037940) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 1044959919260631078) (lf 1515577) (lf 1515577)) (lf 107598678076773038304280612) (lf 3252619)) (node (node (lf 2214731791) (lf 113258154016826) (lf 2214731791) (lf 2214731791)) (node (lf 5973286981) (lf 999889286625263628) (lf 5973286981) (lf 5973286981)) (lf 7584210991) (lf 126452897726518)) (node (node (lf 12416393365) (lf 138553498501216) (lf 12416393365) (lf 12416393365)) (node (lf 123709085573265) (lf 999913477492047908) (lf 123709085573265) (lf 123709085573265)) (lf 8121147479) (lf 136347495268380)) (node (node (lf 92370185240710) (lf 1022435872601735188) (lf 92370185240710) (lf 92370185240710)) (lf 103972048137830297449857048) (lf 3277077) (lf 8456093740))) (node (node (node (lf 1237127) (lf 131953475846196) (lf 1237127) (lf 1237127)) (node (lf 3959857197) (lf 138003608961080) (lf 3959857197) (lf 3959857197)) (lf 66528037642341) (lf 3506559)) (node (node (lf 14027071633) (lf 1032250) (lf 14027071633) (lf 14027071633)) (node (lf 13893214411) (lf 999887088138846228) (lf 13893214411) (lf 13893214411)) (lf 132507057660081) (lf 13691297868)) (node (node (lf 2214830093) (lf 1080989263351119972) (lf 2214830093) (lf 2214830093)) (node (lf 5839167571) (lf 14899773508) (lf 5839167571) (lf 5839167571)) (lf 13872496543863466033208) (lf 8456192028)) (node (node (lf 11342766245) (lf 138003608682518) (lf 11342766245) (lf 11342766245)) (lf 9150562459341049888920) (lf 3473719) (lf 125351036928044))) (node (node (node (lf 1384593) (lf 475190) (lf 1384593) (lf 1384593)) (node (lf 5570601027) (lf 1022435876628267088) (lf 5570601027) (lf 5570601027)) (lf 1958125) (lf 136348368306204)) (node (node (lf 83417800140907063963435012) (lf 8486466157483194499150) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707800064226900869260) (lf 101165136543766) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056439) (lf 15033491552)) (node (node (lf 1826971) (lf 1022431474018287628) (lf 1826971) (lf 1826971)) (lf 9003002018649834406084) (lf 1007675) (lf 1135020364117164060)) (node (node (lf 3020201997) (lf 1022418281220735008) (lf 3020201997) (lf 3020201997)) (lf 14967038159) (lf 3260753) (lf 1032236)))) (node (node (node (node (lf 286739) (lf 13690830894) (lf 286739) (lf 286739)) (node (lf 3557072917) (lf 1044959919126413348) (lf 3557072917) (lf 3557072917)) (lf 1013431976714698912) (lf 3457383)) (node (node (lf 81000833945388945089052676) (lf 125352782102582) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 98531217821735768226848774) (lf 5682263784414951669772) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7315693645) (lf 117656804573230)) (node (node (lf 3825410071) (lf 131955757547606) (lf 3825410071) (lf 3825410071)) (node (lf 62128917192783) (lf 7674728328156437577760) (lf 62128917192783) (lf 62128917192783)) (lf 16980582645) (lf 131950456062064)) (node (node (lf 8338730055520019054755) (lf 138003608616974) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9076798002144061571222) (lf 3293449) (lf 123153758814236))) (node (node (node (lf 172037) (lf 12080070708) (lf 172037) (lf 172037)) (node (lf 66524279119913) (lf 1022431476434206768) (lf 66524279119913) (lf 66524279119913)) (lf 9003074083391570215076) (lf 3187075)) (node (node (lf 3288473613) (lf 1117009263874179130) (lf 3288473613) (lf 3288473613)) (node (lf 7047159881) (lf 999913475881435148) (lf 7047159881) (lf 7047159881)) (lf 8523735119) (lf 8926511158)) (node (node (lf 14564139161) (lf 15301853284) (lf 14564139161) (lf 14564139161)) (node (lf 132506252353741) (lf 14899527718) (lf 132506252353741) (lf 132506252353741)) (lf 8523800631) (lf 123151745138716)) (node (node (lf 126455045701766) (lf 15234924564) (lf 126455045701766) (lf 126455045701766)) (lf 136904298930391) (lf 3293463) (lf 1008905279020367916))) (node (node (node (lf 598033) (lf 9298167918430513791028) (lf 598033) (lf 598033)) (node (lf 8389091373) (lf 1022425980218163268) (lf 8389091373) (lf 8389091373)) (lf 136905372803301) (lf 98965106622492)) (node (node (lf 1812111379) (lf 1135032458745249850) (lf 1812111379) (lf 1812111379)) (node (lf 44535388872717) (lf 96766955749396) (lf 44535388872717) (lf 44535388872717)) (lf 8892402629997261095088) (lf 963883579015348302)) (node (node (lf 1319067) (lf 1117019159881777254) (lf 1319067) (lf 1319067)) (node (lf 14430134467) (lf 999917878491414608) (lf 14430134467) (lf 14430134467)) (lf 136905641238745) (lf 1008918473160097820)) (node (node (lf 11879653541) (lf 1022405086678351898) (lf 11879653541) (lf 11879653541)) (lf 139103322218709) (lf 3440955) (lf 8456192044))) (node (node (node (lf 1646761) (lf 13825065014) (lf 1646761) (lf 1646761)) (node (lf 8338874188302428700867) (lf 15235416144) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941675) (lf 138547525812252)) (node (node (lf 117110136316053) (lf 13825458254) (lf 117110136316053) (lf 117110136316053)) (node (lf 1695823) (lf 990879889286758426) (lf 1695823) (lf 1695823)) (lf 2056419) (lf 16912523388)) (node (node (lf 999887088542466190) (lf 1044959917515800588) (lf 999887088542466190) (lf 999887088542466190)) (lf 9003002017000365523092) (lf 1139548161054703836) (lf 14362001436)) (node (node (lf 1450033) (lf 1022435873407041568) (lf 1450033) (lf 1450033)) (lf 193520556769360) (lf 3490133) (lf 1135032458745249836)))) (node (node (node (node (lf 1138823) (lf 15301640238) (lf 1138823) (lf 1138823)) (node (lf 828761849185206420) (lf 1022418281623388198) (lf 828761849185206420) (lf 828761849185206420)) (lf 843875) (lf 3375473)) (node (node (lf 112159850864772) (lf 136347898544182) (lf 112159850864772) (lf 112159850864772)) (node (lf 8486466154191170060422) (lf 7674512144379207122956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175177933) (lf 98964972453940)) (node (node (lf 5972893717) (lf 9150621006130030886998) (lf 5972893717) (lf 5972893717)) (node (lf 101553901283135817486237712) (lf 999913477223612448) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16980549861) (lf 98959536521244)) (node (node (lf 810740302977712260) (lf 1022399588717477908) (lf 810740302977712260) (lf 810740302977712260)) (lf 1777753) (lf 3326221) (lf 1080990361923141660))) (node (node (node (lf 1220741) (lf 112162266251316) (lf 1220741) (lf 1220741)) (node (lf 12416622745) (lf 1044959919931719728) (lf 12416622745) (lf 12416622745)) (lf 9076870068535266394310) (lf 3416479)) (node (node (lf 5436219409) (lf 1117010363385823290) (lf 5436219409) (lf 5436219409)) (node (lf 15638012103) (lf 87970459942926) (lf 15638012103) (lf 15638012103)) (lf 16040911055) (lf 1089594)) (node (node (lf 18143888236565) (lf 16107159664) (lf 18143888236565) (lf 18143888236565)) (node (lf 132506252353681) (lf 14765391920) (lf 132506252353681) (lf 132506252353681)) (lf 16712130775) (lf 1008905279020367900)) (node (node (lf 3825541159) (lf 1022407285433204758) (lf 3825541159) (lf 3825541159)) (lf 136904298930389) (lf 3244321) (lf 116553870131244))) (node (node (node (lf 1253511) (lf 9298185932829023305780) (lf 1253511) (lf 1253511)) (node (lf 8389042205) (lf 15235317828) (lf 8389042205) (lf 8389042205)) (lf 136905372803241) (lf 113258757996572)) (node (node (lf 12013707411) (lf 131955086458956) (lf 12013707411) (lf 12013707411)) (node (lf 121509793849485) (lf 107762072190996) (lf 121509793849485) (lf 121509793849485)) (lf 811059) (lf 14228185172)) (node (node (lf 14966595735) (lf 1022399588180606988) (lf 14966595735) (lf 14966595735)) (node (lf 48933972254741) (lf 14899937368) (lf 48933972254741) (lf 48933972254741)) (lf 1121531563521933528) (lf 954876376337989660)) (node (node (lf 15637815465) (lf 1022435873004388378) (lf 15637815465) (lf 15637815465)) (lf 123160135106764) (lf 3227975) (lf 1117009263874179116))) (node (node (node (lf 1812045835) (lf 14362001462) (lf 1812045835) (lf 1812045835)) (node (lf 117111747289283) (lf 1044959922616074328) (lf 117111747289283) (lf 117111747289283)) (lf 1958059) (lf 8925921324)) (node (node (lf 954862087250813060) (lf 963886876946251860) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 114912858267791) (lf 101165404979226) (lf 114912858267791) (lf 114912858267791)) (lf 1859763) (lf 1026943869403299936)) (node (node (lf 10625756950164750401552) (lf 1022399588314824718) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 48934106488855) (lf 1139548161054703836) (lf 15033171996)) (node (node (lf 16174686353) (lf 1044959918857977888) (lf 16174686353) (lf 16174686353)) (lf 123710025212113) (lf 3227993) (lf 1135039055815114796)))) (node (node (node (node (lf 1204363) (lf 1080990361923141678) (lf 1204363) (lf 1204363)) (node (lf 1098977826827436180) (lf 1022435873809694758) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1859747) (lf 3482023)) (node (node (lf 13892706443) (lf 1026932871938015290) (lf 13892706443) (lf 13892706443)) (node (lf 5436416071) (lf 84671790792716) (lf 5436416071) (lf 5436416071)) (lf 1957999) (lf 1135006071070359604)) (node (node (lf 10268893333) (lf 1135024762298269782) (lf 10268893333) (lf 10268893333)) (node (lf 132505178595533) (lf 14899478560) (lf 132505178595533) (lf 132505178595533)) (lf 16443547829) (lf 116553870049308)) (node (node (lf 1026919682362613892) (lf 1022418280415428628) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 66526963769429) (lf 3293455) (lf 1135039055815114780))) (node (node (node (lf 188423) (lf 8265105214304626065460) (lf 188423) (lf 188423)) (node (lf 16711622825) (lf 1022425979412856888) (lf 16711622825) (lf 16711622825)) (lf 66527500755045) (lf 3383707)) (node (node (lf 10805715085) (lf 15435874362) (lf 10805715085) (lf 10805715085)) (node (lf 14564335817) (lf 7231817312605183361044) (lf 14564335817) (lf 14564335817)) (lf 13577312605488510992432) (lf 131950321729594)) (node (node (lf 1946378261) (lf 1026943868799320160) (lf 1946378261) (lf 1946378261)) (node (lf 8855446076609906966672) (lf 118759604551736) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 66528306077785) (lf 138546787041308)) (node (node (lf 7046766629) (lf 1022431474689376278) (lf 7046766629) (lf 7046766629)) (lf 136904298930329) (lf 3440943) (lf 116553870164012))) (node (node (node (lf 1253509) (lf 1035926878798266420) (lf 1253509) (lf 1253509)) (node (lf 1450145) (lf 124809469542470) (lf 1450145) (lf 1450145)) (lf 9150634525732254580904) (lf 123151744991239)) (node (node (lf 14161240211) (lf 8855473095452583051340) (lf 14161240211) (lf 14161240211)) (node (lf 121509793800333) (lf 14899380244) (lf 121509793800333) (lf 121509793800333)) (lf 2056437) (lf 1035945571099918422)) (node (node (lf 1269911) (lf 1022408384273760268) (lf 1269911) (lf 1269911)) (lf 121510599237829) (lf 1121531562716496056) (lf 1026933971449659420)) (node (node (lf 11476942986) (lf 15234973722) (lf 11476942986) (lf 11476942986)) (lf 1135030266232471756) (lf 3440975) (lf 15435874348))) (node (node (node (lf 11476770955) (lf 15301640246) (lf 11476770955) (lf 11476770955)) (node (lf 8412670170696942895236) (lf 127558584336488) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056363) (lf 1089580)) (node (node (lf 10256777044238889312262) (lf 8855446078252865290324) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8191291231262545068174) (lf 14899429402) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8389599349) (lf 1080989263820882020)) (node (node (lf 15100813457) (lf 1022408384407977998) (lf 15100813457) (lf 15100813457)) (lf 122610110881991) (lf 210015244730478) (lf 16643981340)) (node (node (lf 3959873587) (lf 1022418281489170468) (lf 3959873587) (lf 3959873587)) (lf 123710025113761) (lf 3375457) (lf 1008905279020367918))))))
set_option maxRecDepth 524288 in
private def p17120 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10824b9c049170907960f281e115510d4627d80e112c50d3e1a783510055258e23d89628bbf045c01985de92c711e40448b808f8f138427485568f63144422785568e47159449e46ef80960e3236ac5130776156a367cad3026e2bda363c5370a260eac2ad426d82060ed429b838d071e0acc13682948ac30d241b6447f8a2611fa2afc55f09ba1582350c3bd0d411af61da83908d6712d416383028d1f016400d819a8c7b12d418f84d08c7315dc302462f806e00e431784ad8472085a21ac417095a14cc21a462f8c5e1bba21ac1a3086918be3e3869704aa19e21bec4e306fa156a295c63f0c7a14aa2dfc5bf03d5183609e89ce8c172b24552813d15e1182625a832509a117de25984cc8bc3187c2f045df86ae271a23bc47709a117260d98a268b3312d419284ca8b1712cc21c44df8a6e0ebc2ab442188321082215c60d0c5a177a210c511089e10aa002c0050f62108426484de89e30eac1c544df8cfe00d401c84de89cf187c30544df9476284c0f189728843001401b8035007200ec3d886bd09e613c423e84df05ce1bbc27386d506da155410e84210f8e1aca210c03500761082273c6c7006e00d401c803b09e6137c13989631342280c0f3820f043e19d223fc3b706d910865388a59059e25ca1eac3e508210a7e313858b00a506a618c8123971e014a002c6cf09be139c39187b108ae11cc1ea84d10d7a1a3c062844b084213cc277847f097214f453889fb016a16642aa81f700e20ed40918129136200bc2e48a65053e086c0cf81a9000a063a2f1c6090c5a18e22e4c9b1005e02d414b802904d2296415281a9939a00fc5268119035228ac11181b70b91166653884df09ce03144fd80b50a7a156c53e82ab02360fb418c85e50bc6189c31785f70b320e9c1d2835306e6265414b802704d229641ab89b1024e03ca4caca6500860ddc4e6812100e2030405d8973132a01d404e4857824201c2367c2ef0f620f54347847309a21c8c27384df03ee0dc45b4855b076a0efc5cc40c58fde03142ad45a98c5e16a2350c3bf00e1031609580c48d1f11cc23e804500960c0434785550d421b3c5388a6505e22652367c4f1008e012c27383910d9e29f41bb8a648d43011c4e6468f808e1a844e6868f04462932347c04914550f563d8872310ae139c26f83d50ab613245b48a7d147613c42738047008a012402589cd132a28ac532839103d20ddc34749c7931e03a42fac5f50b4718c42d14857866e0ccc42b47c584961f123dac7b504961f3a4c7c2a7074d215e1ed8a828d1b16dc0bb43d58d1a0cdc194833317320eac1ea459f83e6026c2e185fd0b3d1a362aa84c908ae2e5c1fd8857008e271c022898f144a291c3468a34944b01245124b97972e0eec5ce8070972f0f5418f8b97173b01140248047149a28ec4e6899514561a3611181e90d192e6e06680fa972f01c41da8b9890af0efc419c33700e1171631685c48c4718b431184da8be3189c2fb43798a620de42f884328b2718c42c947ef825a031606280708f6311cc3d884cc8f8f093c12586748f63137c273825b0ab11af639184ef09ce11cc26f8b9b0d7a113c26684cb0856156421681d5019200ec038801b03aa08e40cb472389ce11cc26f845509961c1e15f85568d7b1af449682390e0e1f1c419470784961ec235ecb9b09ce137c2ac845708aa1af4383824704961fba35ec4730d7a1aec5cb885700e11c1e279847309be1ec410d80370e461c1c038837110af134406382628e47093c12887228f631ec442b4b9b89e6139c26f8b9b089e09042ad8a4d0252086c4d8820b10ae20cc3d8c24f0f612e6e27384df0aae04bc2ac47c784aa1f1a1eac3d515052e661f48a888bd717ac1ad4b978d7a1aec1b84b95874e1636029858d0bf12e3e5c7858a97270aac08d83ed074e0c6c5c8c5f7171f189c2f24b8d817a01c25c5c12f00e10dc60fb81f500e10da61b484e306e12e262b383c096eb15a45ba45c78b8e183e30f860e970f0a1c2194571892a15c231ac5b90c23163402946018c8215e22e5c5fd0b95161630884648b07023455a457f8b0618d21e2c5650afd0f06297857c87271614300434d878201b41e2434b86960d34015438d872613ac1c6457b89621602295c5650a5612a42bd4b858836107c0d44b8387c61042165c2cb059200aa5bccb790c852e0620e841f00552dfe29685788bbb187c2ee4b7d87a212742ba448b89160c34162808d05a5185e2bb861696f7128c2bc4b7396e618f22dfc5bf16f318b430645f18c1e187c2f84b7783ba07fc12245798aca15e25bac3cf08b52dce31f86328b83187c2e045c98466014c2e4858d8c2a1632110c2690529085e10b84e50441036602481c9034d035e06c80d709f50e0601b85130a2a03da1bdc37b070213ea5b8c037024e01c25b7c18703312c060da81bb16012db606a80f0870f035409380f0870b0e1c1c284fa8123012c15b8070801b00d40484005809207240d64001801a001400080530512161c2eac62f0ba92dae2b484990a2e15c25b4c23f048201c22c0c5650a5e16025b3c2c100e10cfe2ff83ee86730ce4034833e85230a440154b65893a0f5a5b1c41908552d8611c821a96bf0aec2ab45ff8aee17fa2b9c5690ae52d7620c8279085d173631b85cc96b715a42b845778c7e18f222dc5190aed116622c806f08b5) (ReplayFast.packedGroup 6 0x106420d8797087e1e4a0cdc419083e074c0cd4c1b94ae0d5c53d4c19883210741af827e86ff106c20e837f052d1936326864f00e1305e53d8a6f07da27e260ac2d9057209f2609c2231369301601b8c048f3b283c4d6820d14911e6620c841b0f2a1e7421e87989823049c07b4c0f92d6050c4d44c0d93fe108c51e4c0b81860cea383c4e909c20b043834a3589d2138451a4c0983a2066a603ca5f14ea0ddc4e24c0581aa01f45c04c0380da01ac22e4c0186c22eb25ffc4a317fb14942bc458d8b1a0e825fdc0d301e12fe6134827e97ef16d42d180e68397072c0d54bf581a6041e08f81068c5b146431644258a0210925f9c0c101920b9a5f8c4c7098a12025f7c4d304c2157a5f6cb6900e2115c2af4beb8966112c2654521883614e42904be986da0b7c1b545218692148226ac37109a7135423384d297cf125c19784ca8c27105c3094be58a1e15c25f1c63b0bf612f2149c2930a720e2a346c29f0d192f8653e89c696bb111c2a1451d8a3a2d72314c6290a85186e2a285ed0c350c9e0bf832696bf0a0c15e8b5e8bc30a1c4e386450bc20bca5efc28706f128ae2518525088e28aa5eec5190ae528ae30b8578884f09dc13741918c8a190c27385ed084e15140c88a2a97b313b410c461997b219122fec5fd0c312ee65dc864297b7111c21386290a89109622384248c5317f43144bd98bf612fa2b1c4870ac5142624385090ac5185e30b84bc9767141c2b1462f88ae18bc038433986720d0c05e83068203009400f810117652f5e03d80b900192f562e185a085db0d845ea42e588ce11d417342e185da11b417242d785c20b5c2404bd5824a03ca090c1210396090a5e9c0ad005a00fc06685870b4617425e8c025004204d22e8c14301d116c6067813701d111862aa82c308be10bc2aa84610926117a182c5c30b610bfe17f83048b2f0fb45ab427584ea17442cb4bcf80d60f225e6c0c90685003e07c800f03492f2e233847505d12f2609683c8978f01bc033834088c3155423042a385460a7a5e2c07d0269136e30784da81bb037427d4bc3819a03a25e0c1c7034d2efe06a80f2977b01f4049459b80ea027404785930b350d3e1b080f285230d3c5d9838b020a0a425ddc1cf03352ede0868bb701a216742d580fa977317b42a245e38bc610925dbc07901392ed61558a6c97670d3c1c74bb189da13e41c741ed83ba07b230ec2b10c392ebe2f686428bff26b41078a0e87e70f142ff83f2975b04a407b4bab817e025a5d4c0b9012d2466258857891e72ea4479839f12312ea61ce8399120d148629084fa974f0f044404ba5896e14e41498436974707ec3114ba18a362d6a2bec56316e615f25cfc49b173b147c5b14b9b80f600aa40fc4b1103d2e6629a8b86972f14dc5c34b9384b21f825c7c39b06b12e1e28a82390ab52e165bc84348b8f171c1124439887610e231ac63502e52df6037806b07952dbe27f863e96c314545b04b6d839606b21f8c06904f90c5e2ff83f08247048c18b4a7d8c8215fc2b14a71891a14142b14a6580fe003252cc2390ab10816010820494070f445014a4d81ae084c0784a4784ea17440294a3b8932145c2b74a35856a0adc2ab4a2b844e0862509c49914250c9e1938410944b076422e45b3824e03c20f9c5890b6607ca30fc48f0c3d16a618e83d1081d15b61e6841281fb03f42d4856c9427145c5b14a03893a15ba35ec4030abd18fe248856284f3126c28e827916c518de24e8b5a8c630e745ab462d893a0f4c2b7462b87a609fa313c1cf033d189628785588c43075c22e461f84e61092122c1dd04890bfe23a82fe8c3b09a414b459f8152167a136c05704d90de620b83788c2b02d45c946138a622e1a1bec4eb06f9181e01f8b9a8c0714dc35e43c18aca0f02212c4150849039e01780e68867105c2194275806609d2047c02d011d03f601f80fc81f700fc07d40ff807e03fa07cc03f01f1026e01e809a813b00f404e41a580820692075c02f01d503a601780e88517010c145428d80860a32144c04305110a3e021828e8afb15942be45fd8c6e181a2c7c63f0b1d16f630a85bc8bcf18542f345d98c2a17622ddc6270b7516ae31385aa8b4b189c2d245d78c4e175a2f7c6030bdd161630f85848bf7187c30e45ed8c5a18aa2e9c62d0bd917462e885d28bd317442fd45db8ba217a22e1c5d10bb516ce2fe85c28b2318c42d944db8c4a136a2c7c62109b51196309846480a7164402945898b1e014a2c3c58900a515b62c38052848b159c12245638ac615b2213c415084d162e20d858a8d670c7c359463d892e18f2002c569000915c62b4857093f70304006445b8ad2116a110c04b044127362b48b7c938f12bc5bf49b1838e2dba1c3c037070d268601b8b6c932b01f400641a78092069a0d5c049035506be02481ae852f012c14b429980960a6214ac04b052906b602481ac833300e40cc4095806a02520c7c41f031d09be20e826e81eb00dc07a40f3806e03ca078c03701e1028602280a0820f011c0834093806a024a04bc035012d03de01b80f6885b10642164439883610e221bc41b086d065e01c8196833f00e40cf419b8072066a0cec039033909f601d827c84f700ec13d428180760a0213fc03b04fd0a0e01d8282885f106421745758ad215d22b7c5690add1c8e2b187228d1f00e434744218926)) (q (ReplayFast.packedGroup 6 0x17ae0338065048517160a08aa48b1f0cbc2694527865e103a21ac24d0fc908a63f2824d0f01089605c816e822721f408989288343146c5d08b650ae5044e2e78113117607fc1128ba10bd60682112c1ff09321fa4126890c83432dac48641138b9e12545d085650a52140c29e83530452246432185ed02260d344348225107e0e6c53c858f0fe1044e29485cf092a2e8411489190c8617b42e287770bd612545d085031062044c0d0422990121cbc12487fe844b1dc439b82290a4d068624a8ba10a5220244188435045207ec46581a1044920fe41f82491169173e45d8caf124d163e0ff85290a060d1c31185cf16ee04fc2c74caf84a21dda314c50304e618a21adc50306b532b603281f88a730f2c1c841a18a7206823f4c7eb06aa1fa2486c7890f0a0d561aa8bfe90d30d1c486443590d212545d0883103f608a4294843516d623222c0c4a30b0110e61a384390c8518a622386290849044e21d8112995707340d64b7f89462dfa654c41b08b22a2a2f5c249049a1eba2c7c503068e0e6c2c785ea994f07c42e34355888e105429285650a06191432184e70bda0d543114575892a15d2652c4af0af1328e64b8c9b09a118e65ff86390bf9328615b838c993f138c1ca4ba3963a2b740a18ab28fe320c45d188688b170c7c16382e685070aec141442f807600e4217435b868e0d6a0d0c1a10b1516f61398c888b5b1fc421e87f4886f14d421b43558a860d5421241a5834a16f42d64439882e10e206bc0d701e9149e2818526971f0d1c5c745fd84e6109225fc4a5088e1214139830d084a17f425e44398a62188a0f5c5c10bf607ac25f81a108710d6e1cd835a974714a45d14c9d824e2efa260c5fb09812f6e2428bda9937030404b4547804e03d203fc07f13f5149e293839b0a8d26560618994993310f44a84c91888625125ecc07d01292ee626e8bd88e3f0944127871e8c33111c2dfcbb917fd15160d185bf0a89171e251848517fe111c30c44358346171c21f84348c37186c25f4833866a20ca2a2c43d0869044e11485290a89001e08980068c5f1154317429187ce0a422c0c4870b0103a608b80e88bb3010c2ec410180be04025e9c10d17a5178625785e088c307642304c8b855e32425b3c11516cd162608a858898ff02ac63f409d815602722e8c1130ba1166e052859a864f0f941934c55857a3152212c4850849184e2558612985b073c0cc46078216181a60cc1c903552dde2b38b7697f30ac45fc40b9817230b253ec2bb18310016235800484430ac411049b1807226c22c0ca7d0b01320e1018c8a971707545c5427b84f6320c13f4c978186025a5cec03f02220a7a288c197173a0662216c5110859325608e829e992731e40794c91823a15041d34c8f818226525b3c20d01d516d606182dd177905ce2da81728903075c5b34085810e02142404c8d818e0d0a645c20100552f060148198830f061c5e04c89858a0b42643c50f1405321627184eb0ab50df61c6853706fa0e2a637c2b305292dd624a8b749787112c2af4611883a106413f451d817e26521bcc287087e0de21d2c10b178509ae30885f90749037e13d8c6f04d60bf206ec0df01b901d603a8c848937126c28e4c85814a023a641c49b0859320615a807098ff01e404e4c5f827200b405a810d18bd17d6021868c81d303a42fa83a29877030c61d4c7d80ee31aa63dc30505192fde5fb817698f3007c0064c77857a09fa63ac2b7052d31ce16f8092825f04bc2aa82c3078d31c605f800c98df09a4158827a98db0aec1e14c6b81620b3c0474c6980ee023a2e5c1d900e116be2e585ae98cf03541a742a380860a8a632c015003201c2631c013002e01c21c0c38101e5318606b80f298bf00fc31a4c5d81e20e061c080d698b714dc29a829698b3076422f45b1822616c262bc0df026901fe03f80810901001e01781770b6a16dc2d1829f000e03a262ac42904f90276178809c8b4f00bc2d34c53805e045c15585a698a30f3c5ee4c4f806a02fc0384589819e083407342318b12172c118434f82520d3a626c3490756144c1b645d98bb21844001828898970d0419d849705d52d9e0648b66951f051409d8a8e9893051c09d8958988f0ddc4e44c4581062e025dbc0a7176d310e4eb83ed13a930e61f68a4294ab30f44ff820f133d2156053898690a70d8408f48518832106c42888550886214a528ca5114aa0a9453645c9987217245074c418236044c4d345a78c22169c0744bbb8832107c5dd4c3f82520d841e54861816e02a44c3462b8c5609f208fc11f01a603ca42ec86110b930f61058209133930ee16e8092987306fc0dc89fc94a30ab41548a50986f051409d89988f1702b405a89668f0f1e1c3c54c3586ca0b7c1404c33842a3022618c4e116b530be53683ed14ed30b603d80a0942b285451b81b5144d28560e181b914290dfe15a837e985729ac1f68a749853269c1f689a4984f27b409b89d4932f268c1bb8996984b04dc06785de983b1e445454a2b890a28aa3c8c41908361e423ccc0d501e91e463cc8c1d0886111c3c84861887a21825fdc11f17f5302620c841f18111e1e20c841b0f0e10fc3c24a3d948228f416789608b3f01040f4859e93d3108c4f440fb821a03ea611c043007e26f2610c4e909ea106c20e8391071e0bd414a4c1f951629ec2a08a4a983b) (ReplayFast.packedGroup 6 0x95441546af83461abc358819509d213dc20c841f09c221642ac855b106a075c22a81f700e20664094821914aa20aa42cc4e108d22d6c44c8419032a13dc20f861f03ea1eec0cc8255043220aa30fc41b11261064447861f112d20d62748419083613845d985589043106c20f8c188b5b16b44f3480d86c20f0a041c037083e107404180d50055068e0d1881a900313dc3fac419083e13843cdcc2d04311d1e4dc89c9086226f22d6cc1313c50abe2348c308347068c20d841f035e0abc51441a389c2065420d841f035e11a45ad85ad04c6057451181a312a209443cd45ad89c211a45ad81950836107c0d784f708322f8c10c85ad034620d44fe45ad88361fd4123885e855f22fc0d1880c83371d1c3944195832a2a2c469819508e21064234841b0b5a200412d84cd055e253444a8239034630240cd89fc9003096c2d68469032a11c426688208b5b252411c885909c211a45ad880104aa16b24a2c94714b522d64a289ea855f252420c841b126a22d44a642ad940a0abc1568a66940b2ed453b494b8832107460a494794da10c450e494593c610c44fb481d903a2a2a469c41b083e072a431ca4f0846281240eca290862298a400c4190836252a3fcca8b14ae108c50847a7935e30944ef419b928e1fe4431419591a608e40cd880111a608e40cd841b083e07640d58419032a28a450881a30f4e20720cac419111e234c11c819b105628440ca87ba9003106420d894510be2f2c3fa40c583b213a420c841b09c228940628cb08f4f20040ca87a691a7106c20c845903b22ddc238846904b613423fdc7470ff61ca412887ce8e8f32ec46982590e8d32ee127824d0f4932e60608c63001932de1618c448c1b183465ac14302722662659c1d916ed31160eb891c9403281c4ae82cf1401219623c841908d2107431582e904f920d63da8c4510c91ed63da8255049e20d2658c47108d2134260dcc1b135d32be0f489e28c1b18344cd4ca984e20db264cc4e909c2156a648ca17086228fa16dc2db04f928664fe8423143132261b1894e99030f3413e49e993d227824a5cc99129531164a581950ff5216620c841b10b12ff61068a0890b3216421e885e83c7284451c81e312e12f9e27484f509ee13bc2708155029e0d42033c06900ce11724a4c41b129116b620c841b0b59253e15d861092932524223843d129d252620c841b1922252225dc4bb14712f8e20c841f18591fe60ca87f8979706545084a539416108c529461f887e187a5d9c55b058618825d7c0db18892e36161845c97130afc1a04901920224925bbc2c112392406089890096cb0afc5c64b6382a22d625a8cb1d16aa0fb45a8466d8cda094c34f40df857a037a5aec3ab0aad124624884ff08862f8c31f4b1b88aa115c0384ab196a62d341788abc8bc30b142f04aa1895e2ff253cc2b5057e0bf221bc44b086d29c6023804b072928ae1d583de8a43084c290494380963202496c41f035e288a14bc2b3052d247620d841908bd119620a848f058a119248dc1d3033122b603e802a910f147c4a18399123921de1aa8039006e08721bcc4ab06f1202616388088bc7191c43b41898312077a28ac48d0bc629c21aac51506aa21bc46348718c8e21c2442cb1b028e2ac243acaa1028a2a52437c647110d21b6323886c902721bc11488a28a3722b4114887486ab14541aa85150a361fa6442822911891cfe11488028a3f0e7c08944fd84521cfa1aac5250a3e13f41aa47798a4a2ffc5d787e88a2b204c28f87791236145453886330aee2e2444147758a5a1dd248dc5151185241e1cc891a878b128c1e248138a2a146c49c47798a2a24ea28fc51f10261f7412c8778920b121c5d941a9854a06a2409c51b0a3e24b2253c4a5094e204a481c903120e10fc4824a0397fe0c4419f4927856a0a5a2e5c2c10b9516ee0968071056a0afc17f45ab86920eac1c7400f8b5616ec00749198a1e15ba41fc497107d187e20c8ca88203015c080429387c20a4a2c5c4970b15142e285861e921b12545d048f5812201c402282fe832314040c847ff846a1ffa465c497099922d621f894686770afc19d4869865e0ba41708bcb059231dc5f3483f865e1342404c31f05f91ffe0e982168fe3073c13146c98a36280a24cc51b0ae510be24c842e8c33125430c464784521e0c12687e68c332e84124884c8b0b12645d0452984e210ec509442584d209f2189c5a5074908ae1ce88f484530c4c115822887df12d41804393894612f21aac48d0af90c4e1288267849e1c82116c567096207742c2422b845a2ffc32383930c8a17ec2ee84a306aa314428c862d04561ddc3a68489062212f4515843b08861de43bd849916c609c4644875b174a0fbc3b7422b845a2ffc32284e706aa18b41a9826716d60c4c5158425062200cc364822a862709343ee4267849a0d5462887da845b0d5428c85710ffd08ae5ff864509ce190c29481ff0ace105428085c70c3228ac2128623016e08b4115831304ce291a1aac7f106aa1f54126876886ab2dac0ff83550fba07fc1aa824d0ef11fc63f887ff8fc209343be47f18ffe1fc424a8ba10f591ffe12384951742093439a47f184921c821b3c4250fd209c41cb83668fd314045ae477184e20dba1f7c39d07dd0a4e1a482928e6f1254304429387520a4a397cac90276051c5608bbd1535))) (q (q (ReplayFast.packedGroup 6 0x4e404785950e160a8c52e83ed14b51c2e3af81c518711c0e385861f0e05020e047807500ee262404189d68ec3257461989608ebf07140df8a411866281a3abc377137e05a4535472d93b204dc4d446d582762762327c04710551856155831517220e822d2c4190836247422e853d097218522cdc11b021a270222fc0430082286a222c11b0232290a220c0b510a90e2e017803113390c7e53b8c4714c10c4e20c841b11be238422388dc8523106c42882910c3e111c42d42db859a0a02062c2df1751014602880c513f1054e1fc8a86829b106420e82bd190231da070c41f083a011403d802b09ea13dc0a9814d01c10a4620d885d10a1052e1588c8117f1048e0228370818b05644c940bf89963072028ca57024602fc0628a5700a2184415c841b05de088420e841918ee034c4a784e909c20a442ab879080a3295c028814a850b0a443c8414b88360bbc110815d1159034e53682f114c1014652b805112960ae420c841d04fa0b6c06980c705de13d4270836b080e0d0423884f70832107c270825d04be232c10d891b020b295432740d3807602645f3405194ae0b6c04c803b00a2011c069814b12c5014652b8c890832107415c827d059a0b6c20d82ef044213a427a839100a2165403a810512d9014652b8c8908360bbc11082b905b600ec14280508543207436f405194be25b40288a74850b322420d822109ea13a41c8810587fe0fa2028c0a5005a17c401e82a100a22e743ab825d1375014609280c706a6106420f81b100e2012402881990b91014602881b10542106420d845f0a7a26f41d140c588360bbc110803b09d213d420c841d13d60bc44f689f505720b6c308827d12b60d4c166802d014a01d42ca85a50be2031464489ef054204144da839106ee2e74088877303620e8c222853d123a27da082c099008e034c0b08962818b0d4c4cd83a502d626d205fc12314ae02fc06289eb020a106420e82b104fa2fe420d861d04420264238847906060e244da828505be27c2142c2cd06a611e4234895b05d201d41b285950626266a082c9eb0836088417a89f4818b295c20c841d018a0ae416d827d059a04142cd8964820b106420e82b904fa106c110831f0c3a0b3430882db013204140a5859b18420eac22c879112dd031604c8a5708e211e420d80c5044218741f38302818b0264238847908320c043af847908e202641808419083a295c14282bd18ee00ec274841b0cae110422f80c50daa295c15e86570876313c432838a8883075c0e68a2d143607a43964285813211c423c828506022984238841908d2106c3b084410ebd0a16238847908d2106c110830306fe132c3e38c1c817f048c52b80bf050a29ba3acc419083a0d4c1408a69059a0b7c03a8966850b1d6420c841d05720a1413e475985b625c20c9c4190836064a3abc2a119290a16166859a8327132431040bf850a048c04c847108f20c2418080bf14ae27c41428419083a1d7c0c9843b057a18ac1c5c5150ecd064e20d876108321d7c238846913ee22d421e87631042133a05fca57017e295c0918479050a11c404c83090602064c3ab8a7d02a213a427a838b0296301c3ac475788361d8420c875f08e211e4234841d05d209f415e844114fd064e23c828508e20264184830114ae195c01d846912c6279c0c982e91365064e52b828508f211c404c83090602195c01d896313ce1d5c27484f509c213dc2778351019602ac01e8a7d0326055c53a419386a6055c38e84190ebe107c4d58c530362064c0cc8a0c8eaf13a404c84f509c2195c27b803b09de0d4420c841d18ee253c3ab815707161d6453a839b0aae1d924f3c28509d213d420c841d1912034c1c88759180e279c1b283f905021d5c3ae82cd0732166c4b449e794e60ddc4e149b389ea106420e84e1050209f415d836a888310f426587628247295c220812312a227c420c841d05be09f4034809692a3273c0a0895a8247110404c8a5712a22a044728123028225c2473cc1f126a12ee54584bb14dd23964a5803b08e211e427a84f70832106c02582210c3a2fe44b1830306ca0e24070412392b202940168a571502252c4ea803d013211c423c830113a60bc409181491331048e4e9894b13aa29f44eb82ab09d213d420c841b083a0d941408c77023e0b344ee8391136604441bb88e50246239a148c47108d2132a082c47b08f2022401d84e909ea13dc277841b083e1384025861d12c604141488c8906a1254652b80bf817e254454049bd86ee272a4a8c2df012d25362ad894988e21064234841b08b2311426842db8832107415c82da8883110454348ad94d60bc452f45158a0a14521f8c419083a01f416f83f118e5036e02380db0d6111060a889f8824710f422081229133184444bc06d01e5225627484f51127011c0258390911f01145cd485f857e30fa42cc2bf079120ae0698b808adf11a42b747f386c20f622b7c4e10add1eee06182dd012d020e0228082852f106c20e82968d63107c20e803511591abe03d89fa8c5f128c25487f28c3f10fc21e8934834713a427085590ab604a458d419583461abc30f84e909c206542ac855b05861ac420c84f708d2106c5ad8263113204b431787bb08b918be238846909a2031c317461f8d5e068c0ca847109ee11a42708b5b1132187c26684d116ee1eee0e982190f76) (ReplayFast.packedGroup 6 0x32d40ba41ab8112046c1a98227018a2e542c680cf13be06ac0a1896506ee255c0b0896c835714f4142409d9502295c4a582ad000e020c20e841900020b34140835306ca052c0d5827d00d2022401e80510236089c238847907e22ea4049830100e606fc01780cf053e274c4bc859d013906fe08d8419134626644ba82f118fe16742d085f1053e176c1d083a700621b4c18c83750a7e2f6a0d5c08900a2046c52b894b00862694017858c8297295c4a5805108822ea43c5400194ae2a044a5805100f62a0452b894b055a001c01e808300020224028811b044e052c0d580c512e2161c2c980e7037e268c4e98365193906fe4a581bf06ca049c5df89de837f26944cc82f112ea05944d541ab94ae252c20c841d186a0b7c4d289a305e22ea44ba414b9502295c4a582ad000e00f4041808900a2046c20c841d005e014c14f85db0b6e023c4b882df05020d4c2c68b95008614f418d84b908860c4a047c0510007050c0bb40018112014408d822714ae252c01d8419083a000c1a986110502016c03682df0f1603142c380530b26176c18a8a5b12ce039c3ac89d50286023c03a8001130e0ddc5d789be81cf04e463440c5805e00c4016876112a90226469845e8007014408d8a571296106406280e700860c542f285f1074e298c2eb82a300060a2c21f86f50db20f34366404380a2046c52b894b007611e423d8419083a296c021837714d626fc0b089d5019e269461a864f0eae0222067c137019d039e52b894b00a201ee05184410f1601ec63940c582360e842f985d5018a02d40598a5b145e0a3c4108946818b0e842fc86150bb2296a041ca571502252c02884190836107411082b10c3a2fe4177827d06e60d4c1b282cd05be0f34062878b010503165408a5708321074158827d05be2fe41b2894b00a230ac1f68c2905b6259a041c11b074218542f48967134a00b40a1865f00a500f6028811b14ae2a044a58419083610745368c2f016a00f411082b10c3a2fe4177827d06e60d4c1668614807b014452b8a81129629b405a8c2f02360ab45308043007a25bc01680e70d1900f6530804300a2295c540894b14da02d4617811b055a106420e8c3505be26b4140802f06a60312003ca571502252c1568051083210742228083000e00f453b8a6d12de30bc05a8c3505be26b4140827d005e0d4c1588a61008603162c68587063e168c06d85b113b900f652b8a810106001c028844512960ab420c841d02960d4c1b2803d148629044b0899f07da02d416f802f04fa0ac451f80430b1a161c1bb85a3137616c406d89d0807b295c540894b02960d940628083000e13a4270855d00a21114156803d1502295c1b28353129601440df8a67134e25a405a83f10356161c62185a30b6106fe5408a5706ca0d4c4a5805102e215040df83ed1852259c16f83f11752309c6218441019f033c2d341bf9502295c1b28353129601440d58925016a11041e68ba912cd031627484e10aba11c420c8469083600bc1c589a717c615042678702807b295c5408083000e13a4270855d129611c420c8469083600f406285410e0a1c34265861e818b25a4062898883572a040288a570b0e014c2d185e91916269c4b485b107e2275a0a5ca571502020c00384e909c21574028844512960ab420c841d05022fe416682df12ca25a44b38961008615041f680b50296047c4aa802f0ebd052e4b2804312d213a427a839112ae0ddc371826a8107106420f81b1010607140df819913fd020e0d8841b083e29240db81ab144d001e1d28051015a111452b8a8112960ab404180e702960d4c1b280071359052e02880ad005a295c20c8bf90bea2982073c05114ae050c09c89ad02962772041ca8100a2295c04180e7028604e44cf89d102970d9406a889881cf295c540894b01060e9402880ad005a13a4270855d088a0ab438585f5147d020e1d28051015a00b427484e10aba111452b8a8112960ab420c841d01ce052c4d383650c220a045fc806d059a29745df82a313ae165409c808282970144056802d14ae106420e8541124a19a409c814b0eca0d4c1b28b950086268a3b2c94b08321074308828100da0b343ac875f0086308c08f89a28ebf106420d80530bb60c6c498843d12551d664d28bbf13a919a62a0866900a1039e1d28051015a00b427484e10aba111452b8a8112960ab40a1870b01ce1504334c6690d19039e0738a5c8e17106420e82b117f209f41e68786874b01442228a571502252c1568419083630ac617870b18520e9452181c501ce297430e8bf907120d4c5e989c081cf07140288143015a00b452b8419083e010c15185870b2a168c073835301d62d9c103819d1411039e01685870b46106420f841d0c220a0403782cd011e0024073819917f90e960288a571502252c617870b1852050c61580ad005a13a4270855d088a0ab401d84f508360fb45208541038a01dc16d8a5b00860a8c2c385950b460e941a983990eb218444c3805b00de2ebc4b98391128a245a1d2c3a502c226fa16dc05114ae106420d861d17f20e241a98bd3137d01de028814314ae2a044a58c2b015a022c20d8c4300ee296c11082fb11c901de0678077005a106420e80430546169c2ca835305b6023a385c051015a00b42228a571502252c20c841d06ca18441408bf900da0b345df8c4300ee)) (q (ReplayFast.packedGroup 6 0x5345f2890d00be01840ba824302c905d601b80390412082c5664165806e00e4592820f15a505860a6890d0d2e0534486867f00be01740308063049a19320a6c11b006e00e40a6869f042e1aac11c86c304521c420a6c11b0cfe081c3364123824619ca0a5c5070b01048e2bd8676824312cc21b411b8cfe093c35b40fd96e6158a07dc35514b103e6343808f0d0103ae01b80390959039e29a844b0aad03861268666819f00fc07e40c589f20dba051c4dd09d60dba050c6bb011e1b0a04ec6a30d56023e28b842e80f702f403d40838562109203dc2b305ee0cf203bcbad06aa3182028c07f107d0136028804d17ae325c16e807704be020a03bca310152262a028c083009a01dc12e805080ef0004138847908d20b8c5d48a690156262a028c0510106013401a800104e211c427a84f7083211a420f84e100f60db409680e100ee30b410e8a55011e07d426582c31971023e03b84190836023a03dc0510106000413884f70832107c270807b185a087404e840314aa306c41d409d855e0f62047c83508b20a444c880ab14d901ee0268bd700ed0146041804d0146014463c812509ee106420f84e1009e03c43cd807680a3020c0268051009e098403bc861130202ac5174051809a028c63c404f806a107c20e888e809b25c402680af014a260400189e502b628ca026c04f009a014414b8971014a000c00082710832106c0218077104209844da897b13de27dc45a89eb06ee24544f48163186618343b94077809e0134001807b104213a402184e10aba014414b8be3183e106420d888d112221e403b831e80f7208412f85ac80a313a427a80510721013e0278970809b25c40588a6f009a25c405780a501460afc041812d011e2604022807b013a0d0406280b300260282062c4e909ea2f240ad8394816711c42348b1b099902760478971015e02944c082f91465023e041804d12e20294047807b1325023e130808f008620843a380b3013a26444c2843112fd02ce41084f7083200e401b8877016601dc6488c3d0d3102ce27b8877006e00e4513879d1492088c34a408f80860afc27b841908362084130808f013a00e401b86fb10ee1a9434d879d000209c42118a19181a088c4db409d808a010c09682bf09d213d427087ef0ab22f241ca812305f22f1a047c0010832106c4bb899112fe260c11186a711161a9421187ef039e25f2041c00313f101364b88003009a013c203840113e1013e0588a6e809b25c405884e909ea01341c8838f07c201d4537404d92e2000c041808f009e027402689b5080a270a04ec9ef080a29ca027c00104e211e423482eb080a27e2026c3eb015e000c026804f0002106420d809d13ca27ac021882104ca0ddc45a828d11aa24542ea82730be60e8204ec4051501023e4b880b1000627b453483f914d5020e4b880a50162106c20e82970532261c17d8a6a80a30acc6104003809e028c00080ad014e000c028878b12a6010c410896f12be01ec4b282650862020c4ab80b312b20344047809d051a0c1407d409d80f62594000827108f20dcc1bb896d12d20be41fd82bf02522034625408f80a202b40418957009e1e2c0538953000620844af804312de01ec4b28431011e00041328045014613dc20d84e112aa02741bb8969057e2e2c5f18961043a25741068223105102ce0b2896c813b31ec303408f8002106420d80390df6108c4ae408380a202b4053895302d225b2028c0a700a2264a03dc2f700e901de000827110c610c450c40758836107463740518d5e000a021c2c1032500f61328288800f069407c4003816628e2000ca57000229f4540400180a2295c20c841d1502252c00082bd18ee09f41a98365059a0b7c00181d7007a001c2d289a7028625a201eca571502252c00082bd083201440b88c17083a18ac0a6843b0079000e52b8001057a2a044a584190836000c6588a24807b1e1428a878c8007295c540894b00020af4001400792ce050c4d2400389d213844a64001800206c40038419083e066446985c88003001c52b8a8112960ab40288419083a0004533800306ca30d40938969177e275c62f811f1381000e000804314ba00f40288a571502252c53380b514ee106420e8c41134e00bc15185b700060d4c14082df011e25a2001c001134e014462080070086022452b8a811296299c05a82ad019e275c00183f112d1000e000805114ae2a044a58c41134e299c05a8043005e29dc52e82a30b6e00f40014043807a014452b8a811296000453380b5000e089c15684190836107411082b117f20bbc13e8365079a0b3416f8c41134e0c544b480c50286179432f829e807b295c540894b00a205c460b400194ae2a044a5805100f6014400083ed000e295c540894b055a020c044803d0236106420e809d005e161c02985930b46170c2f48075050209f41a980690086033c1d18c430a7a01dc5de896680ef296c0a185d117a603ac00889bf040e0a34090894480eb295c540894b00a20fb4615811b059a0b7c4b3814300ee01d40b28986813b014400083ed000e295c540894b055a020c044811b044e106420e8c2906ca30d409382810eb203144b382cd0b0e164c0734001800e295c540894b055a020c044803d00a2046c1138419083a0004166828106a60d940a5809d018a0a7c2c685b7035625544cb89ab02c2) (ReplayFast.packedGroup 6 0x1f9c3ec87df0c5e07f42b284390af1035e5af80d703b60fe456a41eb96d61f745f287e103f2143c5ad848306221f9c1e2823f0c8a0e5c2fd8393087610f42ab85350fbd076e5af80d7157e04ec56141a580521eb413a802916d6210c5f2850f16b6120c23388270a5e211c251882f03b61ff40f881a5108a14d45bd81eb0c8909d6014884c83f300a4287863706be20da047c0290a1e15cc5b5863717b2023c1418c6703f209d46288403106e1eb4421883b0e6a09cc046887484eb07e404783970052143c31b8be5108220dc4238311109a08fe19f83c483f3143c2b9808f18ce18dc5ec8b5b08da119c5f2823f03f2100c20083f5064209d43a6816306061d6c186877c83f307e4102423f80522dac5e8819c840b1f6c3bb824d117507e604780290a1e2d6c23486370ae615a41f5820501ba0f5c1ae81f8840b059c287863707d60d7c2b9808f18ce2f640148b5b08da119c5b58be50a9a0f5c01383b918b60ce417e814f04c6189c1908275061507f60fe81fa83f313ec1028134833f18dc1eb408f82ce07e42878b6b0052023c11f819f070e18dc5ec825d0e421eb413ac275154e083c54c42758292051c56341f98a1e2dac014808f047e067c31b8bd904b60e2a0ccc2470e81041e2cb8b52811f059c5f2850f0ae6156c29a855f011e0b0431b802916d6300c4d08c85057a0db41eb81810821023e5f28b6b0abe143c2ad85350c42053c13140298a1e2d6c2348b6b0ae608e40cc82fb09da2ee40df80ed06c2157c48d8021026a08e40cc850f0ae62d6c23482fb09da06fc1b0855f0a6a2dac5f28bb903a6117416086371236008404a86c7005231d407681071362148c628846d08ce14f40fc808f07d2056c0ba408f88760be413a8b4f16922ba45958b3b021e0ddc047427587420c641a582750af21914307830b0e961d24309875086170c44185876287432bfc0a08ab483f308e40cc850f0ae62d6c23482fb09da06fc1b0855f0a6a2dac5f28bb903a611740fc826286971e243a7830d0eb9066611c850f16b611a45b5857317ca15a41ca834b037e06645cc855f1236074c22e8025112d0d2e2768201123618920ccc395069e01dc09480250a6e06641a5806f08060f0a1cac2391772085c03b8b8683cf079c21187dc83f301a403781f8872314dc2d5438b83ca2ce21bac5371942155a1afc89d048e1f420ffc1ff104d0a0e1af828286e3318c632813486c7142c295860483f7219c0fd882e86a30cbc2b6428b82f205f41584185840206620c1c18503060a2c15883bd080e0a8a145c18503060a2c158833517dd0d2e0cc82350fe10cf60a28aa486432b641078b2686331e3c3d083110ea90c5626086448627074c0ec8122859f0bd41f442758952128c40f4133841608040d3409b87361de2007cc6b059e09d2005c0d10265001e0da800f0b3a026c004800b000d0c16094836318d90bee5b5850f0ad208e45c3862506ba0d8427d82170402246a17cc2fd05820ce217bc2c1068505fe29b83af0f6105ee0bd817f00e10886110861285e712a45ef42db818207e2165c18107ca0c9c2088321022d02ce2aa82628027004c05941a38026068a159c01316c90ac60098b1a855b004c4a142a38026135214fc0130b750a6600988f48523004c419428f8026320a146c01309010a2e0098bec8513004c1a8428580261a82140c01306e109f600982ca84d7004c1a5409180260242015c013005501c6009807084671ef43e982510e39089e27a8771000108865bc89c6835b06b45b681cd0abd01de0948076843f123c2de421d8226146a10dc41b125908662818b8e807b0a7401e420d8946129a105c355043108261aa821e837f0d5410d4165869205920d8c03f15d906461aa81908357125c43441a5894215120c9c0130586075c3f7409d86920eac04e418b8a1e015c025804700b6137427185190a7105d6233846d060105960258047075614dc1c84161920a05365b98b7e82470d5410e411b889a17da08bc01316d103fe00985ca81f30a9401980b50232161a075c3490a6e13c2064c43308560bca050c4ff0a0e23e204ec51306d5023e0db8223046616bc07f40638a6e144c5ae40278046009c09a4061822e02d41f6814517ed017e1aa8203043d017600980711716075c2ac403b802603242408b8b0ab100e6249844f085900de009804710ad00d61aa825b042e086c0e7818b0331004e3788013029a018c03086850a1e1a4402f809d011e1a0c242803900ba12c401b80350076083c5ad8a9b15ae1274211867d02460b3c30b401380c2004c324406182c200e202ec69d03e219d201cc05f013a017403081f9006a00e4050867501c32c8c0f38aaa8143017402f806103f200dc01c8b23041e2b3a047c05d00c207e404780390dfe1a0434c81f1164600dc01a81e7041e2a4a031c06100be018c0a6808f0a7a118c292809d0d22046c01b803901c202840f880f90cea140422385bf0412082c56540e180be1afc34e82490cc9028604e811b0142171c07c40a1829a023c08d85c70142091c34c409d80be1a44258811b006e00e410b822701c2149407586a9013a19dc2808485088e07c430d40eb80be1a4408d82290d7e19e465380a081c303ac34280e10d8100560728a9a802700d401c8aa9006e2b3400a8013027a04d45794161806a00e40f2405f82c2)))) (q (q (q (ReplayFast.packedGroup 6 0x140c1cd89c70c86174c2f683590a8609c4139843b142622f20eec141118e0504102843505a6087c0ee88b307a222ac461839b0ef228ec45e41dd840a10d40a082d3043e228c45984a3138e1914273889d058a22ac46185fd03ba22f210fc8c7114622cc2518c87138e19142ee88ab113a0b1418681dd043e22f2169c43518a2081213ac8f9045221ca122c029045b21bc49d4219873618a2106c22911010506102814108690776186823e8283050440d80290e7e20620a0c14103ba186449b41dd939a31440a084b103ba159c124824d16d61f443ea820d045a0864487890d1079086610c87e1121a210a116c029126a2434424420d91d6243441c41418282321c24e8ba1041a191c1248826841b1f8c12388488283314401481411036083440788151032204425f82c5061a2a8413a8816828308340a081dd0ace116c47e88ef122624ec10c892f0b0a213412987e6828309343e8824d16d61f542448475058a0c340a08bff138e24420a0c6450c82177411685cd05a6135c0a0824488eb23b431c88e8867b0cf4397446586aa1192236c4eb06d9119611d855a88c7149429688b6878b0f144954435886a094412c87c2843309cc23285ef0431117640282291045116e43688e288a721c44784435886a2312228c48b0fcd113612b8251105d108e2c5861d084503f627f80fd17fd11161a384da87af24941eb8928867b052419e44418c7a0fa2215c72d13e104e64f8813913b1050e4fa89ab028625b2047c08f15fd086e5578ad902862c5a054ca45131a28cc4e2821b000f02a4003429788e20a5c183441588da11d426540ad86aa06fc2768558814b02b40528ab6873f138427a8ca9000100f60008271007908ae115839f120d08ae115890886cf07440cb4345915e0e7445441eb83d62bc2083c107163d0b3e229845100e1076e2a8854b09f50646167842b005224942ba8a3b043a116c28c81db090624a4292892317fe248432185ed0c8a139c223819109f20d9a0edc029124a15d451d851912521594292892317fe191432184e70bda111420a850106ce0d140ed862288570b3c2e743d791760dde114887c84ab0f5c1bb82550f890f5e4278831049e1eba1bbc7ed048e2332018c03300622c12167cb5902d62d645a883e9059e05b417783d708562d54575837716950e663a1879f049e1c920efcb1d028e2aca0c6cb1d028a2b72061c0c3177906260c481df031a082a194cb8709da2d82191c3290646045c2af84c904c50cce12783f085ef1d1422087a280cf019c17b423d910e23dc1ce8399121508ee11e823a86070ccc196807081032f5c04a8c9701020c0a18bc317154104f657f8ab5027a2b7a224c89d045221aa1d3c3a70efd111649f88c904522222220c4fd0f4910f623884691292132a0e1c2c3057e133a0e0c1c303822d0a21cc9390fd224f221bc2c3057e134a154c00105520a7453041fd892e10da05dc0bb03fa134221bc2e509a108ee11d8070886718cc2bb8ba6886300041388a5113ee29b44b789dd18be2722217c81d0df90f1e1e38ad2885310a458f40bb808a02ea215cabb15d62bf45db8b1c88532b7c0a18ab4884b11ac23e82e6878f050c556420196da0802043c087026909be13783c681d3074c0744423896a202201dc2bf0075032625580c887f712842484139827225aa1f8c7270e3608a438c4341818e0d021f6c4dd193d0f5e0b38b58843b249410e8900878f11e4238830280f30f9c17f400b80f2002a1e2c22910fd0eae5fa816e874f1cf41148740874b04ec4ed4201830e06bc100820a874701f406a8134871708e4131437f8a1e2d6a1afc147028a2a6a1abc3dd081d088e57e8add027a2aca056c0a7015a2a3208acb0d15c6088c584410b82160454573428989c213dc27a828880d701ac131434b995e25ea1a1cafd02822aca19fcb1d067304ec57e43218182017217dc023124d0be602d8057079102ee05d805c826f2c6456d813715f10b5e53282d684ef03c462e801f001a09da003c10f000d0bae17c813b05f509f6234847905c509de234847905d506160c281be805709f413b802a830b061410b42b38566192a18cc28f037d001e1118006861704a45df406980d201941e340d381a62642007c00f0c150c060378bce85fb18344ad8cb512aa04dc4ac42fb828e2a7217ccaa302822bba137c37f03f109ae03e8c56805700ac135826e805f00bc019802d1529089e2708226818b139406242f183c21f720ccc04503310af60e781d5042d09a616183c881070af4134808308920a52118c22304610b46061834281f3168c07c42c18066291a15cc3770dbd079640988ec807b11a423c82e680230bc463f8bd50079003e0a38a8e800f07a400340098bbe0d5c0048011001d03860f280e084ef09dc01542b38ca6093c3374283875e2e0a13ac645047f12242fd85dd05a214a425e41ff970a15ea0fec045056507ee15c8bcc83f311e4238830081d310a45e08c54819b0ddc06680e880d701ac65641eb87da2be20edc1fd03fe07ea0d2c1790261066605d8070816b2c3459f83ed167902c60588a97016a2a42058c0b1015a2b1206bc049039a01c2047cadf026e2c7a014c029034a094c0cc4029834a07e404780290a1e2d6c2348b6b0c6e15cc5f285690fba14340f587db18a21f54390827301ca035c29185370a6a) (ReplayFast.packedGroup 6 0xb1406440db81d60002004c4e109d200242ad40cd800200cc2c3868d0b2627b44e78c7d12b501a61f18bf4809f27840d989e28013002405483eb009e08e41a98c330a7a0004019841b083e2fec02680bb0396047406689ef13c201a44f140cd805614f4000803302ee1a342db85f1131e28240d98a1e809f049c11c80f680130fac00487c708e21064234841b019a036c64784d1009e2892066c53d07d627e400087a714f502ee2cd81108153000415282a714cd00260008a7b054e00ac29e800114f629bc4d7800912e1013e51a829b005614f4000827114f6306c53189af019a272a015c1a7005604b407680e504720afc274847108d2138402785590516115c05d8043008e057405440ed805613a427b8419083e1384076826101ca156448d820a81db11a423884d101ca08e4027c1a709d213dc20c841b09c207ac2ac402b834e03b4027802b0f7606a40728c8f071503b60c780ed028606bc076c7bb0055013e01a8c6713e2051c4b5402b81ca00ac27484e114b100ae54381a7058604fc0da812900560f0c027836102ce04e2015c1a70aaa04fc234837f0d8e00ac1ec81a8809f04fc07281a7036a04a416183c301da013c13783e883d7082c0ddc1d3171906d60d3855508e213dc20c8469083603941898123171a2f8c26841af82ce0bf20d4c6d513e1069e2748b8701c9063e0f5827d085505161408834827f00c4543411193de04444da411d808200fc4dc4119943a06cc50340b9986e273c09f899a80e706ec0da89fc806b31244a8403187d60f8c00a402b89d213841858c9d0ab500460b5816706b20394008856909e60d6c1af83db005627ec00b825b0182082c0df80ef13f609240108c2c80570d6c2b483db05ba11cc23584d08023059c1ac80e506aa0b5400881a908ce131425984c316b62f5c015837307b20f6c13c820105be00d44fd81f504b60d8401085110b9e02d40a28119023a04ec018402b80220d6416a82b70351004616a801101ca0d542b883d880230d640b3836f092e18b416a82dd01ca0de413183e706e60b7c25c8355017213440d782ad09a612cc10880ed06c2084c10a83850936063c1b5805b005601cc2e78145027608bc0d3801084230d5414e8561042211821bcc44106df0b5407283550ae20f6a1b6c01900ae03ca1b5c26309a6148462c435f8ad20f641ad41a9818206a404b435b874a27ca1acc16706190d2e28f8344868f249437b843f0df1078e3fc81e30fb90ce623884690672133219ec05b00b2247219cccb309a10c9e0fa8302856f12d41f4411d838a06dc0de8b208233046408e429d86f6158213ec00104e22f644ca827c823b043c08e8ae083d7303c4f8414583d62bea055c14501562b22089c93511e6044a10dc2dd181503ae14e82a714b9034626e846c806f0e4403180eb056e00da041cc4d010603aa018caf115c62c6410d80d100610c3618685c515e10c3609d8147153d0bbe26984d1056e12cc14a42e985d2323c1e38b0c85d31b3c58642d78b6a0522048c37d0122157a0a2c145027e2bc212acc8f0291077611681dd07d905261af8aa502922b2208ac10704a902ae09d8ac080632b8c55b8031022a02aa16acb1d02ce0ce2169cadd027e2bf2008c01116690b3e3f181f1103108361a589e4834f2adc2cf8b0881cb023401480e5041a0934417401196662ae4598801115e9046e08d81a6855b11bc23b42ab82ba098a0d7c4d109a612cc655411b823606ba003caeb165a2d0459b800715750a6601486c707b1094e1a4836e81eb03dc07a806518f102c60588824820314dc5fd8391020109261678278819f15dc65240ab8156033a117cb01160e06cc581422d89ba138c1c74113822623fa10fc49d17b1086e10d8b15054e2c3a10dc2ab054a2c4210cc453114d08363d587b30c8e1ea20f6c3b5076601c2080c0f701ea2eb408041dd96fa0ab20d4c0c105ad05061b582d506d904260928c5c81cb092412987c281c70f1445e40df841a2302058c45d1015023604682530492095c3e6409b967202665978b45157a001c576408d889a212a040c4b517ae1acc040406983662e52028c4ff0ac500be197849705d1005604c88c7013222cc102843500a202641f282ef030200a42d4809b09720c9424a84b516ea1cdc48685990822328c03481f501be0b0c0978bad0532042401787c3011a20bc00a88aa805f00bc44d86b5114220b40728ad104362b54058822f0351026e1f281810b5200a462880691182025c01481810f86038c2c2809b011a2a9419e806b02762a7a04dc89b1142026c44f40e38f86160c44d88a1105a0e6c0728adf175a2d5a04cc051086a08140a0809906a600a403483e5030216a404b80e3064a24342088bad0679038e01489350c8e220204cc0990052178c488409987ca06042d48029028207742c2822d06a601a404b818109720f9419e80e300d60eac04c84a30a5a08642bc86450c8617042e981ed06b607c43f1406b993a01ac5df41dd82820d4c014806907ca06042d484b903ba0f940c085a9005201a404b800f01ee304403542199032203c10c881683bb1e645de833c80d301a4193414198a200a413a88fc80a3050446381dd05a6050421a8205005222cc45184630ad222ac1a388c1092a087c1e88a3b0ade230c0d588bd07360de445f84b300a1087e1a388c3113a)) (q (ReplayFast.packedGroup 6 0x2442f8033009a0002029c01309ee03943fa804d808630cc01580330f7602f2015c033009e11a42708b5b008600ac05f40438086004c01987bb17c602f2021c013007600cc027403b89ee106420f80eb01c900065f18003000209c420c8c1f0ff21e52019c01304be004c001846909c22d6c0218cb70012305c2e74013855e0574009402b801230140784013802600243f9802b0066098c619803b0f7601d201dc46908e2133425d8c17128209643f5402b8006106420d84590672098a009c02b00760024001847108d2004c0e18bc9009a133c1f38151043601ca026c00309ee106420d891d18b20c4c0e98a550083039439a40138006106420d8459008213dc20c841f0026067201dc03b0079010600184f7041203943c88a37141e17fc0f08716807b00cc0b380b8807700ac001841908360b0c62c82628067000c2388469099a3072015c00908d213845ad80ec801300241fb8a86801301040044013819206fa004c2af02a6002401d841100d2004a004c03b007a00241ee839f00562f8c00184f7017a252403689a104b6082a015c00308e21064234841b09a200ac22c80da801302ec026803b01520fac001800104e2106420d841f006a019c0298821023a002422c84b9123600cc0668a3d037a2802004c00308e211a426580090f2210c2029c03504b6019a01dc061082201a403083eb08e213dc20c8469083e013405d8053185a0304057820b1042047404484cb00760d4c07a40898006106420d894908b201b404440af80c23014001847108d202bc2658c1d017f27e409d89de815f018402980c1024e1064001841b08b20226238846919460f3464940538822000c238841908d2106c2688459097600c41cc404f800611c423480be806700cc02781770b72179c18d81188067000401980530d1a176c18d89ec80c3022435880cb191e0e7c001800104e211c420c8469083613440158459097602bc604820700c2306c00184190836240a030c00308361064238846909a2116453b89f714da01844d640af80fa000c27b82090bd60032044c0b9000611c427b841908d2107c0338c2d041202bc05f8003129201b404440af89ee08240018a550e661cc4323873a8113075c001824280cf000c238841908d2106c268845909760e6201dc0a90006000401984190836116460f85c9172a29ea009c03d002500ae0018471083211a420d84d108b2239a009c39f07b9000e00184691232004c015801f8832106c33086630cde14142468651032a14cc2be400380060444009801905da00ac27b8419015e2d8434781048027022400180ff080e04b407c80c7057e01c4095802b000209c427484f709de106420d84e10076156400981cd03a6019c0ac820b04ee295400f872a8257000c04480ff025a101407c80c709d211e4270803b002605740ac8b8905320a5a07fcc9901f3000c04480c701f20afc08b40f9800604ac04480c701fe1f1a044ca810222000c27484e1011203e40c9855881f30444044802b09d213dc20d84e10ab203e421d820b1802295439887390e5607fc0ca408980060984044411189c213a4057855a81e300f41ed40af84ba000a039c4e909de056c0ab8288803f28c451081e91315002600481c50372285a004ca49036e289a001c00300e613dc3fa800900ae00640788003177601cc004802b02090026001807310022a0400184e909c201cc2ac81d7008620d42348009005600041388479083610745dd811117e60b9c0d181ed124e007c64780ae82230444270846916b6002409c83bb07bd04e600184e909c201cc2ac800905860512088c00309d21384039855900120b0c41a83bf050103de00082710832106c3fc842e81d730b410440bd80021064545897103ce2842039c25b0007098c11c80090aaa000c60480728007098c00180bd05ba00242aa80f6817b002407580bd09ee082c07cc4e908e21064234841b09c213440dd855881d70024044c555196212ec0648088817b098c60480090aaa12ec65880898056000413884190ff21e4a039c00104e210645188a7f1416294c17840039502000c234807309c22d6c004836107bd000e03984e909c203ac2ac800900560004019841b083a0fac1d78927055202244698a1513f2000c346810d17ea272a039ca8101d6002427484e10ab201cc15f846908e2133420082d101ed01ce039802b08e211a426880eb0976089c05e40f7819201d2039c0f7001213842348b5b1456106c20e8009124e03ac27484e100e6156207bc0eb097611c423484d1001200ac1db80bc81d702cc00440db986601d205ec00108321dac3c982730ea502be00089f914de28444d789df149606f407c858880eb0004138841903c501ce004855508e211a4265802b083612ec3cb88d3103901061fa8a868013002464c401f9042117a004ca8101d6049c004870711a628a40208c3309d213842ab8043147201cc015801f0832106c51284b9015e11a45ad800100660acc11c801306462fec05e80750176036c31a820d03e5007e61d801f047216ca004c009182e0abc2e740ed873e0f62075c0eb150102be00189e5015e256a075c029073e00241ec40c9800209c4234841f03a21442004cc9900120904184802b09d21064234841b09c2155c383843b008607645128609065e0a4433188950cb6195c32a8531050e) (ReplayFast.packedGroup 6 0x137c27188930482003c14880b2803b0ebc00d855f04c20ebc00d84d307fe007201ac5470529006e1f1801b08aa115c22583af02f600d4208826d0521006e00886cb02fe10ec0b286f308961ba437583630dad0046197801b08ae115400883af05060f8c050817a8023004400d845508ae10ec19780af190e001401b8075077e0edc2a4854f005e00e40bd8321009901d6197802f007205ec03a40398cc6195c33882210cb500be24b84b500fe18f200ec0a1030500461978011079a0edc204815d06a100466438011005e060c00d844f190e0cbc008802f003a31dc12f81fc805f0cbc03a402380621972008c01b089e06ac19780af072e0ebc20183f5084600dc64387230036113c21d832f015e0044011865b0cc6195c33884d905e5008e337865b0cc6198432c86570a0a022a00dc0230306163c1978415003600bc02b805900b632e2011c58f065e105400d802f08260efc1de802300b232e2011c58f065e006c20983bd082a00bc24b82e3076e030414281cf085a09fc01189fa8037006c19780b880370f3419784970996163c1df83bd054607d405d801d00360db465c82e504fe00e4056819681770ef41df858f092e132c1e681d50aa632e417282a30472007400d836704f502e62c780b9190e01d205cc2610d7902ce2af8261082502a616187ff00e10296007840c80f7072403d403b807623143f282471095028602386ee811b003c205408b882e14c4222861281070944126868880f7061c099406b86aa14dc11c8b870ab20ed41584061875a0ec4140405387ea003a026c4d3025e098a01dc56b011a00ea008c00f08020ef41df828101660a8a007c011001e01263c1873d0e8208a4014877e808709d44554035864a0f52007c0e50022243400883d1079e00c41f580150822325c01a800f023e05bc03d838c806b03945d0806b0156087c0a44033849a1f8a015c2d7015500460158781005601d41f5801501ca0044198832b019a10e2008c3dd07d60054015807507ee004421c402b806a01d4019832f008601241ee83f7066e00ac1d340498f06010e03a8033066a00d419780e5017e0f74064828104c500d601a807500660cbc19283eb002a1dbc3c1875b0a5a12bc0458600806b01d4019832f064a0c241ee851301ce00d43da80370ede1d343ad85e10ef500d619a8337065e032c232823b17ea13b4275855f024603a423f403380ea00cc02183cd063a0134024877d0f061d6c3bf80350a4a033c319404980ea00cc02183cd009a0b640248053014202e2029c2571099012618e83090142014c05d863b0bf601240308487072610ec2238b9f01c5014e49b88ef1276121c25285630c7617ec25e843b088e02a2026c32b06620c24066804d0efa1e0c24380a50c7617ec1c9843b022e157a026c33106560334072404387ba010c019807507ee0044029404387ba020c03a83f700660044021807507ee00cc008804c81070f74019807507ee0c2446d89370106004449d408389fe0fec31f89330c760a4c2ee845111dd00ce03a83eb00660f3418e80150efa1dbc3b487830eb6121c2838be080670f74041803700ea00cc3b7877d029a1df4284873504720e2c19480bd0abd020e01b878280a7014c3be402b80c61b1c0ec802a80232e5c363806302020b2c041400180020042075c0010211037e000839480ef000403b407f800201fa042c0010109037600080dc81b700041c040d980022fc2069c00109f5033629b8464819708ec2af80690561032608180ef046e069205fc235046e0a4205ec0ef051901d603a878104ce1d0205cc0bb0c6615dc1e080b9110102ee2b18b9281732ffc44140af892e2faa054cb9f125d02962b185090a0e20ea019c0330efa022c3208b7a811715fc3bf8b6f0e99010e02188d6811308e42af8b87047213b4074812280eb0fac5c1801480e7326c186406981de04c2033c93500c3037c49b40538efe03f43c1404d809a0122027c81311dd013612884ff10ce1604463404984b209443e54043926a13fc219863e807b00040938a4d03b500ee39a824b0e8100de1f58014806b158c28384ff0ed900ce2928774805700dc363401f81b2046a009c3eb0479002604580a480070ecc116837480032a0400184e909ea000402d80090076100c5e4815d14e10026000805700aa005c02d80030012007c009803307920f2c1e9800d006a0f9c19d802a8067000402a8017001a00d4019401380020024009801e8077000444a8003067a012c0248047083629ec4e5881d0572298a00fc003067a012c02384e909ea106420d8a7105f2301c37286dd0dbe10fc5424013803e000400b8013187600d200fc01f000100d6000805700aa016402d8371006900ce44a8003067a012c02384190836196c33586610cc610fc18f402b808a012c0fc8003067a106420d866b0cc2198c0158656802700240018001067a016c0278013187e00ec01e401380060cf402580470832106c44a8c170db60d1c18f40098006000419e804b0092011c27484f50836002453880130802301c150402b887e034a009c4710002011423c804b00120c1c27a84e914e20fac4c988ad002a195a004c3f70006000419e83f500b610f400484bb009601245f180f680132254001833d0096011c20c841b0dc21c04384861f063d0006543815d00a6004c01580030086))) (q (q (ReplayFast.packedGroup 6 0x12dc006402987d22b7c0858b53168e2d340d881c1016e00a203cc09d0166021c5e4834d057601e2043c17d01ca027412e812d011602b203cc03f002d01be043821c80db039412f806f02920af416d40678e82099c033406580da01941da8078806b06dc01a409d8302057404cc08d16b100ee0278be9007d001e003803a812f001c3fd4093800e02f2048c0070175023e00382f6811b001c3f94089800e02c2043c00704550216003809080d7001c035407f800e08ca03bc00710f501c600388a480d3001c45c4067800e1e02027c00707b10126003891e8087001c3e6403f800e0f6a01cc00707b60f741d4800e806b00fc0878230800f001c027400d8a760032014c2650581001e01c83eb00d2126402483cf0086012c02986c916d600a401a890d008201fc292839701c6019c314800680230044007404f809e01a60728048809f00e401481a10c5a013c034800700e200d401c8229121a2202038c035007208a4244831109461ee404e880280d3013c01c83770069013e45d890d034218b40348035007200a4033889d062202342448039094600d401485fb072610ec223844301c622fc11f8ba5058a013a034c62d0072243401480351166019c034889c80df319c079811f040605bc05381988083000c00a4039848a231a01ac0290efe00a4019c0331185001e22488d88007055412f800b04ba05640ae8099030e05740a7800302aa060412f817902fa001c01a80410c5a025c07083a1007101060ee80a4806b15cc5ee81dc800f09740c3815d02aa00ec099820b1772085c03784f309f20e3c03b8b588007056429b802902aa060412f817902fa09740ae86c7000600d41ec800701ae071c07d804115062ca4075820f15b901a61ce8a0280c3051c58f402f87520c2a00dc083020e081200cc01b04be0064018800080332d64017801904be006c0318428805f097c00d8063191e023c00cc0e504be00641f5800f00c2005200cc90d0fe6006412f802f0f760c32017c25f0036018c12f81070b9d006612f8c8f18ce003c00c856907b20f6c072836501de01c4212401984be319c007820504be319c007801b00c607d40fb8107005e0e1c00c890d065a0f6a017cc6701aa097c00d8063020e131c2628085005e0624072406380a60002017c107010e036200bc0e506aa094c01b80e506aa094c05180c506d200bc0968859018e03ec1898016805f00bc170851d05a500be5d58b630445004601483b700220f72012c00f08250076002802e803702fc012825f03ee07d412d801d0052006c00b83d88037097c0fb81f504b6007400d8205004a00a42af8b99170e32142648063020e02241ec835501de0344034814107d218740b483ee811300a41ef80ef01120282048c0b9073101ae02983d880bb0b24213404b8802024a01ac05d012100960fb81f5006a005c12f825b003a006c0258129060a00945d6404b83ea096c05f8185089e02b2022c16b16b1005e1dc83bb002d00d612f81f703ea096c00e801b03210076022800f003a157a00dc25b03ee07d402e855f099201ac00d802904be04540fb81f500ba157c0258c85006a05ac301403583ea07dc02e855f00962f0c22a86c700d6097c1c4813107ce00d205fc029007500962108024817b0bdc199819a804b06140798025185a02a205dc7dd049a096446740b98172094412687f681731f2412c88d0815f2f5c0ac82ea80ef0d84092840300ed02960cf83d880ef029403b40a98406082a053c2350fe2082a052c3c30a6e0f2a050c3db06d102760f880a081271014007408d8c8a2ffa03ac7bf0f6e08a43eb4043808601d445540438052010c47e40758e3e23ea011c3b1075a008c1d483e1064a18f41ab80230e6d018e0fb804a807b14dc03183490a261b1c01e809c801b003403a4053801a014a045c00d0151020e00680a480ff0034046406b801a01aa030c00d00c1003e006800e80f300340664071801a0c9a02ec00d03d9016e006830280b3003418c4057801a0a2a02ac00d00b9012e00682b0808f003414f4045801a0a12011c00d050100660068b70802f01c4006c0450096003400b82ff00b5005e32e801700460394006804500960fa40ba8ba10cba020c33d82590d89005e00b8181008a005c1f1804700ae05ba00bc05502ca022c006804b008a01e43688019002e197409a836d001a02bc03f813680ab015402c80a680ab005c32e8055031618dc049808b00ae0c32045c15d001a0114025807900b72ac4368402b80560632006c057001a05c418480af0096011402d80b9068232340ae82c704be0c1c005849f01160fcc102408b815e1a4c045870e8173003432e804b008e0fac1ff8407071a0052006c65d00aa005c006830c81670ff42018b58815f02bc02cc65d04a21ae202bc05700aa016402d8370815f1974057802901061b12057c0af014f029c38a40af921a039432e40a78d5a1b14114871281430c545ff408b83e21a2a03fc6e7061e1bb203ac355051e034a029c3f900a5002e005807f1571002e0458075161604ec0508ae500ea2c2c08680a7001616440b9400b8142002c57240a182d62ce2045caf502ce2ce203fc16d167101d60ae8b38809b03745e2403987e21ca200ec4c90825006e1d785370036137c27188930abe00742698335066e045a00ec01d075e006c2af81d50a6e) (ReplayFast.packedGroup 5 0x31c4010800b175600a45eb81550012097400f809a800b02ac001c005000600340c0800e8027079410c400d800a000c0058031080600dc4298023044a0c32001c00304ba0394001800d04720f5c01a80e50006002c11a8005024e016c01f4003800600341d04003801600140468013009e00cc00680050026023400d8003002a00741ce807700d208a4024401d82e2002c02f8097062e009200ac01b0006096412886310f81003607280050016057400c8062800b00140ae8b58800b00140188083000a00c41f580150752047c02140058686002c0028bf5007a02bc0b783e9003a00140578bf502de0d0c01e83e9040a326c005802d001a011c64b809502ea0bec5a8403d8016000402140058016001400080af008a05ba002c0e5001614dc002803d00ca036a01ec00b000a00f2027c0570abd010e057816e8017002c072403b80562d44055814904d600ea01ac099020d0096033807f04b20934038400d806a013c17a802480170024006800b059e025c5ff86410afe010c11487b903e2093c0444043900e07c40288042801b08e4004806b002600340aa815902ba2e640d6809a80d7000c00c401180220212031c0630109007600e80848047008c042400180020212030c2ef0109007e00f808480bf0204042405b80b6021202ec4370109015e02b808480ab149c042404f82420212023cca3010901063598084800b0014042403588960212016c4b5010900a624b8084804b134c042401b8082019a00cc0090715004e131800980ce097c004830d018202ac00c825b01ca00a41aa8bb9002603bc00d8b870772015200dc0e50032097c004830d0052004c0f7801b0936025c04280330b8e024200dc25f001201ca009c25b041613cc00c80df0025002600c825f00120fac0b3801501060ec41d683a900da2efc0c6400984be002412a401780c22ad2004c163004a096c072816702be01ec5ac80e5040e006412f8c67003616d400b8885156a00b40a3800915c62c4c58482a70069009612d825f161a019c1748b410276051c57b8aad0b6a319c05a8025040900a60e782da8027011c047825f00ba013c023808f04be01ac009800f0052017c5e280aa8053097c0358029069d01ae047805d831a077c1d1833e808f011c1288092808f1d0412c87cf0e82011c042825902961ee2023c8b104b201d2009c149061a047c64e830b00d62214105800f176201bc089821d04a2004c1a588b702c20d12014c25b0151005e16c81fa801b019c03c80b3010e0d345e482b504ba027407282bb002e0d7402e8353053604b4134885906020b340be815504be002c01482c70556011c5448a79013e)) (q (ReplayFast.packedGroup 2 0xe0c5588024801f0034003801900060e8c000400d829e000a000c0050016000400b40058006003401b80390016014c00780410052012c008802700120184002400f82c6000a006c031001a000c01b802f01050036001800b0062103c02a80c31745001655880128007000c006813d02ba0012006c00502ba) (q (ReplayFast.packedGroup 1 0x2002c00302ce2a240058003001a058c020800f0852002c001800d02c6003c0138007003200141eb800906aa01f40268059046e00ec015805d0792) (ReplayFast.packedGroup 0 0x338003000a2f6400680070032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17120 : (runProg 6 (evenMask 217) (s17120,get4 s17120 0) p17120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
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
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h30 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h109 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17120 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5207 u87 87) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1270 121),Z6370,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2491,Z3762⟩,⟨⟨(R u65 Z208 65),(R (R (R Z5484 u45 45) u91 91) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1763,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1763,Z1763⟩,(R u117 Z2752 117),(R Z4166 u86 86)⟩,⟨⟨Z523,(R Z5773 u127 127),Z523,Z523⟩,⟨Z2026,Z7398,Z2026,Z2026⟩,(R u57 Z2948 57),Z4680⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6054,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,Z2221,(R (R Z3237 u31 31) u47 47),(R (R (R Z4881 u45 45) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5309 u87 87) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1340 u94 94),(R Z6434 u46 46),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2560,Z3833⟩,⟨⟨(R Z330 u87 87),(R Z5529 u93 93),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u4 Z1827 4),Z6785,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2807 53),(R (R (R Z4340 u45 45) u91 91) u109 109)⟩,⟨⟨(R u68 Z580 68),(R (R Z5817 u45 45) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z2061,Z7499,Z2061,Z2061⟩,(R u121 Z2982 121),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109)⟩,⟨⟨Z917,Z6140,Z917,Z917⟩,Z2264,Z3390,(R (R Z4900 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5390 u45 45) u109 109),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1439 96),Z6510,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2670,Z3882⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5562 u45 45) u93 93) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u68 Z1863 68),(R (R Z7067 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R Z2883 u64 64),(R Z4410 u93 93)⟩,⟨⟨(R u30 Z660 30),Z5848,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z2081,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2081,Z2081⟩,Z3072,(R (R (R (R Z4818 u45 45) u78 78) u93 93) u109 109)⟩,⟨⟨(R u4 Z987 4),Z6214,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2289,Z3540,(R (R Z5106 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5412,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1649 96),Z6646,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2717,(R Z4028 u78 78)⟩,⟨⟨Z436,Z5699,Z436,Z436⟩,⟨Z1970,Z7197,Z1970,Z1970⟩,(R u121 Z2932 121),Z4608⟩,⟨⟨(R u79 Z744 79),Z5986,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2175,(R Z3104 u128 128),(R Z4854 u78 78)⟩,⟨⟨(R u30 Z1087 30),Z6294,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2432,Z3684,(R (R (R Z5168 u45 45) u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5228 u87 87) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u30 Z1299 30),Z6382,(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R Z2501 u128 128),Z3778⟩,⟨⟨Z225,(R Z5488 u91 91),Z225,Z225⟩,⟨Z1787,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1787,Z1787⟩,(R u53 Z2756 53),(R Z4184 u86 86)⟩,⟨⟨Z546,Z5786,Z546,Z546⟩,⟨Z2030,(R (R Z7422 u64 64) u128 128),Z2030,Z2030⟩,(R u57 Z2953 57),Z4696⟩,⟨⟨(R u65 Z843 65),Z6082,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2233,Z3352,(R Z4885 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5322 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1398,(R (R Z6446 u64 64) u128 128),Z1398,Z1398⟩,Z2602,Z3859⟩,⟨⟨(R u4 Z340 4),(R Z5542 u93 93),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u4 Z1834 4),(R (R Z6805 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2817 53),(R Z4354 u91 91)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5822 u45 45) u109 109) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z2066,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2066,Z2066⟩,(R u57 Z3003 57),(R (R (R Z4767 u78 78) u86 86) u127 127)⟩,⟨⟨(R Z966 u87 87),(R Z6154 u46 46),(R Z966 u87 87),(R Z966 u87 87)⟩,Z2269,Z3422,(R (R Z5073 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5394 u45 45) u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u30 Z1506 30),Z6526,(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2694,(R (R Z3978 u78 78) u86 86)⟩,⟨⟨(R u68 Z379 68),(R Z5566 u93 93),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u117 Z1903 117),(R (R Z7081 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2904,(R (R Z4483 u45 45) u109 109)⟩,⟨⟨(R u30 Z669 30),(R Z5861 u127 127),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u121 Z2112 121),(R Z7820 u47 47),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3086,(R Z4838 u78 78)⟩,⟨⟨(R u68 Z1002 68),Z6226,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2293,Z3585,(R (R Z5111 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5424 u91 91) u93 93),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u65 Z1689 65),(R Z6658 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2738 117),(R Z4039 u78 78)⟩,⟨⟨Z462,(R (R Z5726 u45 45) u109 109),Z462,Z462⟩,⟨Z1974,(R Z7280 u47 47),Z1974,Z1974⟩,(R u121 Z2936 121),(R (R Z4628 u45 45) u109 109)⟩,⟨⟨(R u79 Z749 79),Z6010,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2184,(R u121 (R u117 Z3136 117) 121),(R (R (R Z4860 u45 45) u78 78) u109 109)⟩,⟨⟨Z1135,Z6318,Z1135,Z1135⟩,(R (R Z2448 u109 109) u127 127),Z3696,(R Z5172 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5260 u45 45) u87 87) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1316,(R (R Z6398 u64 64) u128 128),Z1316,Z1316⟩,(R Z2505 u128 128),Z3806⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z5500 u91 91),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1802,Z6733,Z1802,Z1802⟩,(R u53 Z2761 53),(R (R (R Z4222 u45 45) u87 87) u109 109)⟩,⟨⟨(R u4 Z555 4),(R (R Z5793 u45 45) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z2044,Z7463,Z2044,Z2044⟩,(R u121 Z2974 121),Z4722⟩,⟨⟨Z864,Z6094,Z864,Z864⟩,Z2239,Z3359,(R Z4889 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5333 u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1415 u32 32),(R Z6478 u46 46),(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2623,Z3868⟩,⟨⟨(R u4 Z347 4),(R (R Z5550 u93 93) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u68 Z1848 68),(R (R Z6877 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2821 53),(R (R Z4368 u91 91) u127 127)⟩,⟨⟨Z595,(R (R Z5829 u45 45) u109 109),Z595,Z595⟩,⟨Z2071,(R (R Z7666 u64 64) u128 128),Z2071,Z2071⟩,(R u57 Z3013 57),(R (R Z4784 u78 78) u91 91)⟩,⟨⟨Z970,(R (R Z6168 u64 64) u128 128),Z970,Z970⟩,Z2275,Z3430,(R Z5082 u86 86)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5403,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u30 Z1510 30),Z6606,(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2704,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u1 Z398 1),(R Z5582 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1945 u46 46),(R Z7125 u47 47),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z2909 u128 128),(R (R Z4524 u45 45) u109 109)⟩,⟨⟨(R u79 Z735 79),(R Z5868 u127 127),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u121 Z2125 121),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3093,(R Z4844 u78 78)⟩,⟨⟨(R u68 Z1010 68),Z6250,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2388,Z3613,(R (R (R Z5130 u45 45) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5463 u91 91) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1712,(R (R Z6672 u64 64) u128 128),Z1712,Z1712⟩,(R u117 Z2742 117),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R Z487 u78 78),(R Z5751 u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1984,(R (R Z7306 u64 64) u128 128),Z1984,Z1984⟩,(R u121 Z2940 121),(R (R (R Z4646 u45 45) u109 109) u127 127)⟩,⟨⟨Z758,(R (R Z6026 u64 64) u128 128),Z758,Z758⟩,Z2188,(R (R Z3206 u94 94) u128 128),(R Z4869 u78 78)⟩,⟨⟨Z1186,(R Z6334 u46 46),Z1186,Z1186⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3721,(R (R Z5182 u86 86) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5289 u45 45) u87 87) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1336 u94 94),Z6418,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u121 (R u117 Z2538 117) 121),Z3827⟩,⟨⟨Z281,(R (R Z5508 u91 91) u127 127),Z281,Z281⟩,⟨Z1817,(R Z6745 u47 47),Z1817,Z1817⟩,(R u117 Z2784 117),Z4290⟩,⟨⟨(R u4 Z563 4),Z5811,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z2055,(R (R Z7478 u64 64) u128 128),Z2055,Z2055⟩,(R u121 Z2978 121),(R (R (R Z4753 u78 78) u86 86) u91 91)⟩,⟨⟨(R Z913 u86 86),Z6106,(R Z913 u86 86),(R Z913 u86 86)⟩,Z2243,Z3382,(R Z4895 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5365 u45 45) u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1433 96),(R (R Z6490 u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2661,Z3876⟩,⟨⟨(R u68 Z361 68),(R Z5557 u93 93),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u68 Z1857 68),(R (R Z6981 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2859,(R (R (R Z4392 u45 45) u93 93) u109 109)⟩,⟨⟨Z654,(R (R Z5835 u45 45) u109 109),Z654,Z654⟩,⟨Z2077,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2077,Z2077⟩,(R u121 Z3039 121),(R Z4794 u78 78)⟩,⟨⟨(R u4 Z980 4),Z6182,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2282,Z3472,(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5407 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u30 Z1520 30),(R (R Z6628 u64 64) u128 128),(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2713,(R Z4012 u78 78)⟩,⟨⟨(R u65 Z422 65),(R (R Z5684 u45 45) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1961,(R Z7160 u47 47),Z1961,Z1961⟩,(R u57 Z2928 57),Z4565⟩,⟨⟨(R u95 (R u79 Z739 79) 95),Z5966,(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨(R Z2157 u46 46),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3100 u128 128),(R Z4850 u78 78)⟩,⟨⟨(R u68 Z1016 68),(R Z6278 u46 46),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R Z2397 u78 78) u109 109),Z3647,(R (R (R Z5157 u45 45) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5478 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1755,(R (R Z6685 u64 64) u128 128),Z1755,Z1755⟩,(R u117 Z2747 117),(R (R Z4134 u86 86) u93 93)⟩,⟨⟨(R Z514 u15 15),(R (R Z5765 u45 45) u109 109),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z2012,(R (R Z7387 u64 64) u128 128),Z2012,Z2012⟩,(R u121 Z2944 121),Z4656⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6038,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,(R Z2210 u47 47),(R (R Z3232 u47 47) u64 64),(R (R (R Z4877 u45 45) u78 78) u109 109)⟩,⟨⟨(R (R Z1231 u86 86) u87 87),(R (R Z6346 u64 64) u128 128),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,Z2484,Z3729,(R (R Z5189 u86 86) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5214 u45 45) u87 87) u91 91) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1271 121),Z6372,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2493,Z3763⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5485 u45 45) u91 91) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1764,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1764,Z1764⟩,Z2753,(R Z4174 u86 86)⟩,⟨⟨(R u79 Z526 79),Z5775,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z2027,Z7399,Z2027,Z2027⟩,(R u57 Z2949 57),Z4681⟩,⟨⟨(R u96 Z803 96),Z6058,(R u96 Z803 96),(R u96 Z803 96)⟩,Z2223,Z3331,(R (R (R (R Z4882 u45 45) u78 78) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5310 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1349,(R Z6438 u47 47),Z1349,Z1349⟩,Z2576,Z3837⟩,⟨⟨Z334,(R (R (R Z5534 u45 45) u93 93) u109 109),Z334,Z334⟩,⟨(R u4 Z1828 4),(R Z6789 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2808 53),(R Z4346 u91 91)⟩,⟨⟨(R u68 Z581 68),(R (R Z5819 u45 45) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z2062,(R (R Z7511 u64 64) u128 128),Z2062,Z2062⟩,Z2999,(R (R Z4762 u78 78) u86 86)⟩,⟨⟨Z935,Z6142,Z935,Z935⟩,Z2266,Z3413,(R Z4901 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5391 u45 45) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1444 u91 91),Z6514,(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2671,Z3883⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5563 u45 45) u93 93) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u68 Z1864 68),Z7074,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2892,(R Z4414 u93 93)⟩,⟨⟨Z663,(R Z5851 u127 127),Z663,Z663⟩,⟨Z2082,(R Z7730 u47 47),Z2082,Z2082⟩,(R Z3073 u64 64),(R (R Z4822 u78 78) u93 93)⟩,⟨⟨(R u4 Z989 4),(R Z6218 u46 46),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2290,Z3550,(R (R (R (R Z5107 u45 45) u86 86) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5414 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z6650 u64 64) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,Z2718,(R Z4032 u78 78)⟩,⟨⟨Z440,(R Z5706 u127 127),Z440,Z440⟩,⟨Z1971,(R (R Z7201 u64 64) u128 128),Z1971,Z1971⟩,(R u121 Z2933 121),Z4609⟩,⟨⟨(R u95 (R u79 Z745 79) 95),Z6000,(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,Z2177,(R u57 (R u53 Z3110 53) 57),(R Z4855 u78 78)⟩,⟨⟨Z1088,Z6298,Z1088,Z1088⟩,(R u79 Z2434 79),Z3689,(R (R (R Z5169 u45 45) u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5233 u87 87) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u30 Z1300 30),(R Z6386 u46 46),(R u30 Z1300 30),(R u30 Z1300 30)⟩,Z2502,Z3780⟩,⟨⟨Z228,(R Z5494 u91 91),Z228,Z228⟩,⟨Z1788,(R (R Z6710 u64 64) u128 128),Z1788,Z1788⟩,(R u53 Z2757 53),(R (R Z4188 u86 86) u127 127)⟩,⟨⟨(R u4 Z548 4),(R Z5787 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z2032,(R (R Z7433 u64 64) u128 128),Z2032,Z2032⟩,(R u57 Z2954 57),Z4697⟩,⟨⟨(R u65 Z845 65),(R Z6086 u46 46),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2236,Z3353,(R Z4886 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5326 u91 91) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1403,(R (R Z6448 u64 64) u128 128),Z1403,Z1403⟩,Z2607,Z3860⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5543 u45 45) u93 93) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u4 Z1836 4),(R (R Z6828 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2818 53),(R Z4362 u91 91)⟩,⟨⟨(R u68 Z589 68),(R (R Z5825 u45 45) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z2067,(R Z7620 u47 47),Z2067,Z2067⟩,(R u57 Z3010 57),(R (R Z4768 u78 78) u87 87)⟩,⟨⟨(R Z967 u91 91),(R Z6158 u47 47),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2271,Z3425,(R (R Z5074 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5395 u45 45) u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1507 30),(R (R Z6530 u64 64) u128 128),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2697,(R (R Z3980 u78 78) u86 86)⟩,⟨⟨Z387,(R Z5567 u93 93),Z387,Z387⟩,⟨(R u117 Z1907 117),Z7093,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2906 u128 128),(R (R Z4484 u45 45) u109 109)⟩,⟨⟨(R u79 Z732 79),(R Z5862 u127 127),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u121 Z2117 121),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3087,(R Z4840 u78 78)⟩,⟨⟨(R u68 Z1004 68),(R (R Z6230 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2294,Z3586,(R (R Z5112 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5446 u45 45) u91 91) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u65 Z1692 65),(R Z6662 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2739 117),(R Z4040 u78 78)⟩,⟨⟨Z466,(R (R Z5728 u45 45) u109 109),Z466,Z466⟩,⟨Z1975,(R (R (R Z7289 u46 46) u64 64) u128 128),Z1975,Z1975⟩,(R u121 Z2937 121),(R (R Z4632 u45 45) u109 109)⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R Z6014 u46 46),(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,Z2185,Z3158,(R Z4864 u78 78)⟩,⟨⟨(R Z1151 u31 31),Z6322,(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2454,Z3707,(R Z5174 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5267 u87 87) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1317,(R (R Z6400 u64 64) u128 128),Z1317,Z1317⟩,(R Z2506 u128 128),Z3808⟩,⟨⟨(R Z277 u86 86),(R (R Z5502 u91 91) u127 127),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1808,Z6736,Z1808,Z1808⟩,(R u117 Z2780 117),(R (R Z4252 u87 87) u127 127)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5795 u45 45) u109 109) u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z2047,(R (R Z7467 u64 64) u128 128),Z2047,Z2047⟩,(R u121 Z2975 121),Z4724⟩,⟨⟨Z877,(R (R Z6098 u64 64) u128 128),Z877,Z877⟩,Z2240,Z3373,(R Z4890 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5334 u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1419 u32 32),(R Z6482 u47 47),(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2634,Z3873⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5551 u45 45) u93 93) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u68 Z1851 68),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2833 117),(R Z4374 u93 93)⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R (R (R Z5831 u45 45) u109 109) u127 127),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨Z2072,(R (R Z7672 u64 64) u128 128),Z2072,Z2072⟩,(R u57 Z3014 57),(R (R Z4785 u78 78) u93 93)⟩,⟨⟨(R u4 Z973 4),Z6170,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2276,Z3443,(R Z5085 u86 86)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5404,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u30 Z1517 30),(R Z6614 u46 46),(R u30 Z1517 30),(R u30 Z1517 30)⟩,Z2705,(R (R Z3996 u78 78) u93 93)⟩,⟨⟨(R u65 Z415 65),(R (R Z5586 u93 93) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1948 u46 46),(R (R Z7127 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R Z2910 u128 128),Z4529⟩,⟨⟨(R u79 Z736 79),Z5954,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z2136,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2136,Z2136⟩,Z3094,(R Z4845 u78 78)⟩,⟨⟨(R u68 Z1012 68),Z6266,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2391,Z3641,(R Z5146 u86 86)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5465 u45 45) u91 91) u109 109),Z175,Z175⟩,⟨Z1729,(R Z6674 u46 46),Z1729,Z1729⟩,(R u117 Z2743 117),(R (R Z4122 u86 86) u87 87)⟩,⟨⟨(R Z488 u78 78),Z5757,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1998 u47 47),(R (R Z7319 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2941 121),(R (R (R Z4648 u45 45) u109 109) u127 127)⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z6028 u64 64) u128 128),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,Z2189,(R (R Z3207 u94 94) u128 128),(R Z4871 u78 78)⟩,⟨⟨(R Z1207 u32 32),(R Z6336 u46 46),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3725,(R Z5183 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5291 u45 45) u87 87) u109 109) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1337 u94 94),Z6422,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u121 (R u117 Z2544 117) 121),Z3828⟩,⟨⟨(R Z302 u15 15),(R Z5522 u93 93),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1818,(R (R Z6747 u64 64) u128 128),Z1818,Z1818⟩,(R u117 Z2785 117),Z4294⟩,⟨⟨(R u4 Z564 4),Z5814,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z2056,(R (R Z7482 u64 64) u128 128),Z2056,Z2056⟩,(R u121 Z2979 121),(R (R (R Z4754 u78 78) u86 86) u93 93)⟩,⟨⟨Z914,Z6110,Z914,Z914⟩,Z2245,Z3384,(R (R Z4897 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5374 u45 45) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1435,(R (R Z6492 u64 64) u128 128),Z1435,Z1435⟩,Z2666,Z3877⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5559 u45 45) u93 93) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u68 Z1859 68),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2878,(R Z4398 u93 93)⟩,⟨⟨(R u30 Z655 30),(R (R (R Z5836 u45 45) u109 109) u127 127),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z2078,(R Z7720 u47 47),Z2078,Z2078⟩,(R (R Z3050 u91 91) u127 127),(R Z4796 u78 78)⟩,⟨⟨(R u4 Z982 4),Z6190,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2284,Z3501,(R (R (R Z5101 u86 86) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5408,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z6630,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,Z2714,(R Z4016 u78 78)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5686 u45 45) u109 109) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1963,(R (R Z7162 u64 64) u128 128),Z1963,Z1963⟩,(R u57 Z2929 57),Z4596⟩,⟨⟨(R u79 Z740 79),Z5970,(R u79 Z740 79),(R u79 Z740 79)⟩,(R Z2159 u46 46),(R Z3101 u128 128),(R (R (R Z4851 u45 45) u78 78) u109 109)⟩,⟨⟨(R u53 Z1032 53),(R Z6280 u46 46),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R Z2398 u78 78) u109 109),Z3651,(R (R (R Z5165 u45 45) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5479 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1760,(R (R Z6686 u64 64) u128 128),Z1760,Z1760⟩,(R u117 Z2748 117),(R (R Z4136 u86 86) u93 93)⟩,⟨⟨(R Z515 u15 15),(R (R Z5766 u45 45) u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z2021,(R (R Z7391 u64 64) u128 128),Z2021,Z2021⟩,(R u121 Z2945 121),Z4674⟩,⟨⟨(R u79 Z791 79),Z6042,(R u79 Z791 79),(R u79 Z791 79)⟩,Z2216,(R (R Z3233 u31 31) u64 64),(R (R (R Z4878 u45 45) u78 78) u109 109)⟩,⟨⟨(R u57 Z1239 57),(R (R Z6348 u64 64) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2485,Z3732,(R (R Z5192 u86 86) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5220 u87 87) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1282 u91 91) u93 93),Z6374,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,Z2495,Z3775⟩,⟨⟨(R u65 Z218 65),(R (R (R Z5486 u45 45) u91 91) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1765,(R Z6702 u47 47),Z1765,Z1765⟩,(R u53 Z2754 53),(R Z4178 u86 86)⟩,⟨⟨(R u79 Z532 79),Z5779,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z2028,Z7403,Z2028,Z2028⟩,(R u57 Z2951 57),Z4683⟩,⟨⟨(R u96 Z804 96),Z6074,(R u96 Z804 96),(R u96 Z804 96)⟩,Z2226,Z3337,(R Z4883 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5312 u87 87) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1363 u31 31),(R Z6440 u47 47),(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2581,Z3839⟩,⟨⟨(R u4 Z335 4),(R Z5540 u93 93),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u4 Z1831 4),(R (R Z6792 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2809 53),(R Z4350 u91 91)⟩,⟨⟨(R u68 Z583 68),(R (R Z5820 u45 45) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z2064,(R (R Z7521 u64 64) u128 128),Z2064,Z2064⟩,(R u57 Z3000 57),(R (R Z4764 u78 78) u86 86)⟩,⟨⟨Z938,Z6146,Z938,Z938⟩,Z2267,Z3415,(R (R Z4903 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5392 u45 45) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1473 u31 31),(R Z6522 u47 47),(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2675,Z3884⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5564 u45 45) u93 93) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u53 Z1874 53),Z7076,(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2895,(R Z4416 u93 93)⟩,⟨⟨(R u30 Z664 30),(R Z5856 u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z2083,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2083,Z2083⟩,(R Z3074 u64 64),(R (R Z4824 u78 78) u93 93)⟩,⟨⟨(R u4 Z990 4),(R Z6222 u47 47),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2291,Z3575,(R (R Z5108 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5417 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u1 Z1663 1),(R (R Z6652 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2736 53),(R Z4034 u78 78)⟩,⟨⟨Z459,Z5719,Z459,Z459⟩,⟨Z1972,(R (R Z7237 u64 64) u128 128),Z1972,Z1972⟩,(R u121 Z2934 121),Z4612⟩,⟨⟨(R u79 Z746 79),Z6002,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2180,(R u57 (R u53 Z3116 53) 57),(R Z4856 u78 78)⟩,⟨⟨(R u30 Z1090 30),Z6302,(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R u79 Z2436 79),Z3691,(R (R (R Z5170 u45 45) u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1302,(R Z6390 u47 47),Z1302,Z1302⟩,(R Z2503 u128 128),Z3787⟩,⟨⟨Z248,(R Z5496 u91 91),Z248,Z248⟩,⟨Z1789,(R (R Z6730 u64 64) u128 128),Z1789,Z1789⟩,(R u53 Z2758 53),(R (R Z4196 u87 87) u91 91)⟩,⟨⟨(R u4 Z551 4),(R (R Z5789 u45 45) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z2033,(R (R Z7443 u64 64) u128 128),Z2033,Z2033⟩,(R u57 Z2955 57),Z4699⟩,⟨⟨(R u65 Z854 65),(R Z6090 u47 47),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2237,Z3355,(R Z4887 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5328 u93 93),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1404,Z6466,Z1404,Z1404⟩,Z2608,Z3861⟩,⟨⟨(R u4 Z345 4),(R Z5544 u93 93),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u4 Z1837 4),(R (R Z6838 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2819 53),(R Z4364 u91 91)⟩,⟨⟨(R u68 Z590 68),(R (R Z5826 u45 45) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z2068,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2068,Z2068⟩,(R u57 Z3011 57),(R (R Z4773 u78 78) u87 87)⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z6162,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,Z2273,Z3427,(R (R (R Z5080 u45 45) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5396 u45 45) u109 109) u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u30 Z1508 30),(R (R Z6532 u64 64) u128 128),(R u30 Z1508 30),(R u30 Z1508 30)⟩,Z2699,(R Z3986 u78 78)⟩,⟨⟨(R u1 Z389 1),(R Z5570 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1924,(R (R Z7094 u64 64) u128 128),Z1924,Z1924⟩,(R Z2907 u128 128),Z4489⟩,⟨⟨(R u79 Z733 79),(R Z5865 u127 127),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u121 Z2119 121),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3088,(R (R (R Z4841 u45 45) u78 78) u109 109)⟩,⟨⟨(R u68 Z1006 68),(R (R Z6232 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2385,Z3591,(R (R Z5113 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5453 u91 91) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u65 Z1700 65),Z6666,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2740 117),(R Z4042 u78 78)⟩,⟨⟨Z476,(R (R Z5729 u45 45) u109 109),Z476,Z476⟩,⟨Z1976,(R (R (R Z7291 u47 47) u64 64) u128 128),Z1976,Z1976⟩,(R u121 Z2938 121),(R (R Z4636 u45 45) u109 109)⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z6018 u47 47),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,Z2186,(R (R Z3179 u46 46) u64 64),(R Z4865 u78 78)⟩,⟨⟨(R Z1153 u31 31),Z6326,(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2472,Z3710,(R Z5176 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5269 u45 45) u87 87) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1328,Z6402,Z1328,Z1328⟩,(R u57 (R u53 Z2512 53) 57),Z3823⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z5505 u91 91) u127 127),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1814,Z6740,Z1814,Z1814⟩,(R u117 Z2781 117),(R Z4254 u91 91)⟩,⟨⟨(R u4 Z560 4),Z5802,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z2052,Z7474,Z2052,Z2052⟩,(R u121 Z2976 121),(R Z4732 u127 127)⟩,⟨⟨Z882,(R (R Z6100 u64 64) u128 128),Z882,Z882⟩,Z2241,Z3375,(R Z4891 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5339 u93 93) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1431 96),(R Z6484 u47 47),(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2635,Z3874⟩,⟨⟨(R u4 Z352 4),(R Z5552 u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2835 117),(R Z4375 u93 93)⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R (R Z5832 u45 45) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z2073,(R (R Z7677 u64 64) u128 128),Z2073,Z2073⟩,(R u121 Z3027 121),(R (R (R Z4791 u45 45) u78 78) u109 109)⟩,⟨⟨(R u4 Z976 4),Z6174,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2278,Z3470,(R (R Z5087 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5405,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u30 Z1518 30),Z6622,(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2709,(R Z4004 u78 78)⟩,⟨⟨(R u65 Z418 65),Z5675,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1955,(R Z7149 u47 47),Z1955,Z1955⟩,(R Z2911 u128 128),(R (R Z4558 u45 45) u109 109)⟩,⟨⟨(R u95 (R u79 Z737 79) 95),Z5958,(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨Z2138,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2138,Z2138⟩,Z3098,(R (R Z4848 u78 78) u127 127)⟩,⟨⟨(R u68 Z1013 68),Z6270,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2395 u109 109),Z3642,(R (R (R Z5149 u45 45) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5466 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1734,(R Z6678 u47 47),Z1734,Z1734⟩,(R u117 Z2744 117),(R Z4126 u86 86)⟩,⟨⟨(R Z491 u78 78),Z5759,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z2008,(R (R Z7342 u64 64) u128 128),Z2008,Z2008⟩,(R u121 Z2942 121),Z4649⟩,⟨⟨(R Z780 u15 15),Z6030,(R Z780 u15 15),(R Z780 u15 15)⟩,Z2197,(R (R Z3208 u94 94) u128 128),(R Z4873 u78 78)⟩,⟨⟨(R u96 Z1226 96),(R Z6338 u47 47),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2481,Z3726,(R (R Z5186 u86 86) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5302 u87 87) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1338,Z6426,Z1338,Z1338⟩,(R u121 (R u117 Z2550 117) 121),Z3829⟩,⟨⟨(R Z303 u15 15),(R (R (R Z5524 u45 45) u93 93) u109 109),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u4 Z1822 4),(R Z6775 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2787 117),Z4298⟩,⟨⟨(R u4 Z566 4),(R Z5815 u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z2058,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2058,Z2058⟩,(R u121 Z2980 121),(R (R Z4757 u78 78) u86 86)⟩,⟨⟨(R Z915 u86 86),Z6114,(R Z915 u86 86),(R Z915 u86 86)⟩,Z2248,Z3385,(R Z4898 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5382 u45 45) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1436,Z6502,Z1436,Z1436⟩,Z2667,Z3880⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5560 u45 45) u93 93) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2880 u64 64),(R Z4400 u93 93)⟩,⟨⟨Z657,(R (R (R Z5837 u45 45) u109 109) u127 127),Z657,Z657⟩,⟨Z2079,(R (R Z7722 u64 64) u128 128),Z2079,Z2079⟩,Z3052,(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109)⟩,⟨⟨(R u4 Z984 4),Z6206,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2285,Z3503,(R (R Z5104 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5409,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z6634,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,Z2715,(R (R (R Z4020 u45 45) u78 78) u109 109)⟩,⟨⟨(R u65 Z430 65),Z5693,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1965,(R (R (R Z7169 u46 46) u64 64) u128 128),Z1965,Z1965⟩,(R u121 Z2930 121),Z4600⟩,⟨⟨(R u95 (R u79 Z741 79) 95),Z5974,(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,Z2163,Z3102,(R Z4852 u78 78)⟩,⟨⟨(R u53 Z1038 53),Z6286,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2399 u78 78) u109 109),Z3675,(R (R (R Z5166 u45 45) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5481 u45 45) u91 91) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1761,(R (R Z6688 u64 64) u128 128),Z1761,Z1761⟩,(R u117 Z2749 117),(R Z4142 u86 86)⟩,⟨⟨Z517,(R (R (R Z5767 u45 45) u109 109) u127 127),Z517,Z517⟩,⟨Z2024,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2024,Z2024⟩,Z2946,Z4676⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6046,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,Z2219,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z4879 u45 45) u78 78) u109 109)⟩,⟨⟨(R u57 Z1242 57),Z6350,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2487,Z3756,(R (R (R Z5200 u45 45) u87 87) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z5227 u45 45) u87 87) u93 93) u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1288,Z6378,Z1288,Z1288⟩,Z2498,Z3776⟩,⟨⟨(R u65 Z219 65),(R (R (R (R Z5487 u45 45) u91 91) u109 109) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1782,(R (R (R Z6706 u47 47) u64 64) u128 128),Z1782,Z1782⟩,(R u53 Z2755 53),(R Z4182 u86 86)⟩,⟨⟨(R Z543 u91 91),Z5783,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z2029,Z7411,Z2029,Z2029⟩,(R u57 Z2952 57),Z4688⟩,⟨⟨(R u65 Z840 65),Z6078,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2232,Z3351,(R Z4884 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5319 u45 45) u91 91) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1394,Z6442,Z1394,Z1394⟩,Z2582,Z3854⟩,⟨⟨(R u4 Z339 4),(R (R Z5541 u93 93) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u4 Z1833 4),(R Z6803 u47 47),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2810 53),(R Z4352 u91 91)⟩,⟨⟨(R u68 Z586 68),(R (R Z5821 u45 45) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z2065,(R Z7554 u47 47),Z2065,Z2065⟩,(R u57 Z3002 57),(R (R Z4765 u78 78) u86 86)⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z6150,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,Z2268,Z3417,(R (R (R Z5072 u86 86) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5393 u45 45) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u30 Z1505 30),(R Z6524 u47 47),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2677,Z3885⟩,⟨⟨(R u68 Z378 68),(R (R (R (R Z5565 u45 45) u93 93) u109 109) u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u117 Z1900 117),(R Z7079 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2901,(R (R Z4482 u45 45) u109 109)⟩,⟨⟨(R u30 Z666 30),(R Z5859 u127 127),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u57 Z2086 57),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3075 u64 64),(R (R (R Z4825 u78 78) u93 93) u127 127)⟩,⟨⟨(R u68 Z999 68),(R Z6224 u47 47),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2292,Z3577,(R (R Z5109 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R (R Z5423 u45 45) u91 91) u93 93) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u1 Z1668 1),Z6654,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u117 Z2737 117),(R Z4038 u78 78)⟩,⟨⟨Z461,Z5720,Z461,Z461⟩,⟨Z1973,(R (R Z7247 u64 64) u128 128),Z1973,Z1973⟩,(R u121 Z2935 121),(R (R Z4624 u45 45) u109 109)⟩,⟨⟨(R u95 (R u79 Z747 79) 95),Z6006,(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,Z2183,(R u57 (R u53 Z3123 53) 57),(R Z4857 u78 78)⟩,⟨⟨(R u30 Z1093 30),Z6306,(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R u79 Z2445 79),Z3692,(R (R (R (R Z5171 u45 45) u86 86) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5250 u45 45) u87 87) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1305 30),Z6394,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R Z2504 u128 128),Z3789⟩,⟨⟨Z250,(R (R Z5498 u91 91) u127 127),Z250,Z250⟩,⟨Z1790,Z6732,Z1790,Z1790⟩,(R u53 Z2759 53),(R Z4220 u87 87)⟩,⟨⟨(R u4 Z554 4),(R (R Z5792 u45 45) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z2038,Z7462,Z2038,Z2038⟩,(R u121 Z2973 121),(R Z4720 u127 127)⟩,⟨⟨Z859,(R Z6092 u47 47),Z859,Z859⟩,Z2238,Z3357,(R (R Z4888 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5332 u45 45) u93 93) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1409,Z6470,Z1409,Z1409⟩,Z2611,Z3866⟩,⟨⟨(R u4 Z346 4),(R Z5548 u93 93),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u4 Z1838 4),(R Z6871 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2820 53),(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5827 u45 45) u109 109) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z2070,(R (R (R Z7631 u47 47) u64 64) u128 128),Z2070,Z2070⟩,(R u57 Z3012 57),(R (R Z4777 u78 78) u87 87)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z6166 u64 64) u128 128),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,Z2274,Z3428,(R Z5081 u86 86)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5401,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u30 Z1509 30),Z6602,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2703,(R Z3988 u78 78)⟩,⟨⟨(R u1 Z392 1),(R Z5575 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1937,(R (R Z7117 u64 64) u128 128),Z1937,Z1937⟩,Z2908,Z4520⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z5867 u127 127),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨(R u121 Z2123 121),(R Z7834 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3092,(R Z4842 u78 78)⟩,⟨⟨(R u68 Z1008 68),Z6234,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2386,Z3593,(R (R (R Z5114 u86 86) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5456 u45 45) u91 91) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1706,(R (R Z6670 u64 64) u128 128),Z1706,Z1706⟩,(R u117 Z2741 117),(R Z4044 u78 78)⟩,⟨⟨Z482,(R (R (R Z5731 u45 45) u109 109) u127 127),Z482,Z482⟩,⟨Z1977,(R Z7303 u46 46),Z1977,Z1977⟩,(R u121 Z2939 121),(R (R Z4642 u45 45) u109 109)⟩,⟨⟨(R u79 Z753 79),Z6022,(R u79 Z753 79),(R u79 Z753 79)⟩,Z2187,(R Z3205 u128 128),(R (R (R Z4868 u45 45) u78 78) u109 109)⟩,⟨⟨Z1182,Z6330,Z1182,Z1182⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3713,(R Z5181 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5286 u45 45) u87 87) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1335 u94 94),Z6406,(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R u57 (R u53 Z2518 53) 57),Z3826⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z5507 u91 91) u127 127),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1815,Z6742,Z1815,Z1815⟩,(R u117 Z2782 117),(R Z4258 u93 93)⟩,⟨⟨(R u4 Z561 4),Z5808,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z2053,(R Z7476 u47 47),Z2053,Z2053⟩,(R u121 Z2977 121),(R (R Z4752 u78 78) u86 86)⟩,⟨⟨(R Z911 u86 86),Z6102,(R Z911 u86 86),(R Z911 u86 86)⟩,Z2242,Z3380,(R Z4894 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5355 u45 45) u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1432 96),Z6486,(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2660,Z3875⟩,⟨⟨(R u4 Z353 4),(R Z5556 u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u68 Z1854 68),(R (R Z6945 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2844 117),(R (R (R Z4390 u45 45) u93 93) u109 109)⟩,⟨⟨Z653,(R (R (R Z5834 u45 45) u109 109) u127 127),Z653,Z653⟩,⟨Z2076,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2076,Z2076⟩,(R u121 Z3028 121),(R Z4792 u78 78)⟩,⟨⟨(R u4 Z978 4),Z6178,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2280,Z3471,(R (R Z5092 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5406,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u30 Z1519 30),(R (R Z6626 u64 64) u128 128),(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2710,(R Z4008 u78 78)⟩,⟨⟨(R u65 Z421 65),(R (R Z5683 u45 45) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1959,(R (R Z7151 u64 64) u128 128),Z1959,Z1959⟩,(R u57 Z2927 57),(R (R Z4560 u45 45) u109 109)⟩,⟨⟨(R u79 Z738 79),Z5962,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z2151,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2151,Z2151⟩,(R Z3099 u128 128),(R Z4849 u78 78)⟩,⟨⟨(R u68 Z1015 68),Z6274,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R Z2396 u78 78) u109 109),Z3645,(R Z5154 u86 86)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5473 u45 45) u91 91) u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1743,Z6682,Z1743,Z1743⟩,(R u117 Z2745 117),(R (R Z4130 u86 86) u91 91)⟩,⟨⟨(R Z492 u78 78),(R Z5760 u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z2010,(R (R Z7352 u64 64) u128 128),Z2010,Z2010⟩,(R u121 Z2943 121),Z4652⟩,⟨⟨(R Z784 u32 32),Z6034,(R Z784 u32 32),(R Z784 u32 32)⟩,Z2198,(R Z3209 u94 94),(R (R (R Z4876 u45 45) u78 78) u109 109)⟩,⟨⟨(R u96 Z1228 96),Z6342,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2482,Z3727,(R Z5188 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5303 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1339 u94 94),Z6430,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u121 (R u117 Z2551 117) 121),Z3830⟩,⟨⟨(R u79 Z322 79),(R Z5526 u93 93),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u4 Z1825 4),(R (R Z6778 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2806,Z4306⟩,⟨⟨(R u68 Z574 68),(R Z5816 u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z2059,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2059,Z2059⟩,(R u121 Z2981 121),(R (R Z4758 u78 78) u86 86)⟩,⟨⟨(R Z916 u86 86),Z6126,(R Z916 u86 86),(R Z916 u86 86)⟩,Z2254,Z3388,(R Z4899 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5383,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1438 96),Z6506,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2668,Z3881⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5561 u45 45) u93 93) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u68 Z1862 68),Z7060,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z2881 u64 64),(R Z4406 u93 93)⟩,⟨⟨(R u30 Z658 30),(R Z5842 u127 127),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z2080,(R (R Z7726 u64 64) u128 128),Z2080,Z2080⟩,Z3066,(R (R Z4811 u78 78) u91 91)⟩,⟨⟨(R u4 Z986 4),Z6210,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2287,Z3539,(R (R Z5105 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5411 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z6642 u47 47),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,Z2716,(R Z4023 u78 78)⟩,⟨⟨(R u65 Z431 65),Z5698,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1968,(R (R (R Z7171 u47 47) u64 64) u128 128),Z1968,Z1968⟩,(R u121 Z2931 121),Z4604⟩,⟨⟨(R u95 (R u79 Z743 79) 95),Z5978,(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,Z2173,(R Z3103 u128 128),(R Z4853 u78 78)⟩,⟨⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R Z6290 u64 64) u128 128),(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,(R Z2400 u78 78),Z3683,(R (R (R Z5167 u45 45) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5482 u45 45) u91 91) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1762,(R Z6694 u46 46),Z1762,Z1762⟩,(R u117 Z2750 117),(R (R (R Z4158 u45 45) u86 86) u109 109)⟩,⟨⟨(R Z518 u15 15),Z5770,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z2025,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2025,Z2025⟩,(R u57 Z2947 57),Z4678⟩,⟨⟨(R u79 Z793 79),Z6050,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2220,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z4880 u45 45) u78 78) u109 109)⟩,⟨⟨(R u57 Z1248 57),Z6358,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2489,Z3758,(R Z5201 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17120 ok17120)
