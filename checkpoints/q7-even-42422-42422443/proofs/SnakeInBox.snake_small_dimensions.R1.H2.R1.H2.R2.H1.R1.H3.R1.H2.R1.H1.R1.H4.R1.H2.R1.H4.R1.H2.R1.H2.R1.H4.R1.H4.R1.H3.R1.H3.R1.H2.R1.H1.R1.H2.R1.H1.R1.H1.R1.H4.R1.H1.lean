import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s26375 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 138552156323916) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416071) (lf 1044959921273897028) (lf 5436416071) (lf 5436416071)) (lf 16980484301)) (node (node (lf 1155085) (lf 126452897808486) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 9298167931624653324364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206733) (lf 1153011674895384602) (lf 15101206733) (lf 15101206733)) (lf 8523800663)) (node (node (lf 10256777044238822162438) (lf 119858310889516) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685090997) (lf 1022431474018287628) (lf 12685090997) (lf 12685090997)) (node (lf 52232909905995) (lf 1153030368069730352) (lf 52232909905995) (lf 52232909905995)) (lf 3244301)) (node (node (lf 88521357582479) (lf 98963563380788) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021045) (lf 140748226584608) (lf 139100906021045) (lf 139100906021045)) (lf 128108474179749) (lf 3260741))) (node (node (node (lf 873787397950750854) (lf 119857371365381) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 7046897705) (lf 14362280022) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 6789077436038792790028) (lf 14564335817) (lf 14564335817)) (lf 62129856913457)) (node (node (lf 96217938927759) (lf 1008908581716361274) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458762415) (lf 1035951066443415636) (lf 131404458762415) (lf 131404458762415)) (node (lf 981902380672499858) (lf 1153018272367902752) (lf 981902380672499858) (lf 981902380672499858)) (lf 1007707)) (node (node (lf 5972959257) (lf 9371972904725949218860) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 1022425976594284558) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510256205) (lf 1153029269363392572) (lf 6510256205) (lf 6510256205)) (lf 3195163)) (node (node (lf 158336117121040) (lf 123157516910646) (lf 158336117121040) (lf 158336117121040)) (node (lf 140200551866551) (lf 1022431475763118118) (lf 140200551866551) (lf 140200551866551)) (lf 8781695141208057757862) (lf 3211609))) (node (node (node (lf 204817) (lf 15033171975) (lf 204817) (lf 204817)) (node (lf 11611234467) (lf 126459138850916) (lf 11611234467) (lf 11611234467)) (node (lf 5436448837) (lf 8560172032700990390284) (lf 5436448837) (lf 5436448837)) (lf 2007219)) (node (node (lf 3288604689) (lf 119857371365460) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 9298167939321234718810) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415255) (lf 1153012775078117412) (lf 135804250415255) (lf 135804250415255)) (lf 1139548161054703804)) (node (node (lf 1270064574753816586) (lf 126455514972206) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 66524279136297) (lf 1022425977131155478) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332690018385) (lf 140751984640088) (lf 53332690018385) (lf 53332690018385)) (lf 3260711)) (node (node (lf 12013854883) (lf 8486529194683838267446) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 855785090914435128) (lf 13356277955) (lf 13356277955)) (lf 909421) (lf 3424613))) (node (node (node (lf 1646761) (lf 1008918475777507404) (lf 1646761) (lf 1646761)) (node (lf 97318390292645) (lf 981896874993287244) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415695) (lf 7674566193072293806102) (lf 14027415695) (lf 14027415695)) (lf 8389566565)) (node (node (lf 1269907) (lf 95669054717996) (lf 1269907) (lf 1269907)) (node (lf 12148170899) (lf 138546787582064) (lf 12148170899) (lf 12148170899)) (node (lf 103971162662587912732344344) (lf 8560181054193896308774) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17249059040)) (node (node (lf 120409073901723) (lf 12080283700) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665770) (lf 124804905287706) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1153045214162190496) (lf 3178809)) (node (node (lf 1026915284316102818) (lf 9298077849736501100602) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 125357748953282) (lf 936852083230507068) (lf 125357748953282) (lf 125357748953282)) (lf 1859755) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 8486322024707362447494) (lf 15033172052) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973286981) (lf 124807858077766) (lf 5973286981) (lf 5973286981)) (lf 7584211047)) (node (node (lf 9887797121270128132100) (lf 11678236718) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637904994343) (lf 1035940072535146572) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085556937) (lf 1153024869035114522) (lf 123709085556937) (lf 123709085556937)) (lf 17114783975)) (node (node (lf 100615985488019) (lf 11543642156) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058213) (lf 140752723214348) (lf 12685058213) (lf 12685058213)) (node (lf 104576584825607806998102042) (lf 972874282844225584) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162383)) (node (node (lf 105014032031895) (lf 8486529193584326639668) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685058221) (lf 846766896543399972) (lf 12685058221) (lf 12685058221)) (lf 9003056068993060733092) (lf 3211591))) (node (node (node (lf 1105927) (lf 11678048302) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 125358956118106) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 7674566187574735667212) (lf 6107537483) (lf 6107537483)) (lf 13577312605488510795824)) (node (node (lf 10671480971) (lf 14631026778) (lf 10671480971) (lf 10671480971)) (node (lf 7010555477762724118670) (lf 125352379449428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385285) (lf 1153024869437767712) (lf 5973385285) (lf 5973385285)) (lf 2056411)) (node (node (lf 12416393367) (lf 100067235512366) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669463) (lf 1044959917650018318) (lf 135802102669463) (lf 135802102669463)) (node (lf 1567305452923551820) (lf 1153040264479834172) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 3211553)) (node (node (lf 10805829777) (lf 12214796342) (lf 10805829777) (lf 10805829777)) (node (lf 105015642808479) (lf 140752723427366) (lf 105015642808479) (lf 105015642808479)) (lf 62129454243941) (lf 3359067))) (node (node (node (lf 598041) (lf 15436144742) (lf 598041) (lf 598041)) (node (lf 12550791339) (lf 139653278580836) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 1153049057351761932) (lf 114912724082885) (lf 114912724082885)) (lf 2056419)) (node (node (lf 10805715087) (lf 1026938373388664918) (lf 10805715087) (lf 10805715087)) (node (lf 797232803100295312) (lf 9298194960918998990938) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 972895731106496662) (lf 8560118002699601379364) (lf 972895731106496662) (lf 972895731106496662)) (lf 14093884496544902398014)) (node (node (lf 10671579275) (lf 139649654702126) (lf 10671579275) (lf 10671579275)) (node (lf 94300641405253634983526424) (lf 1044959918186889238) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 6510288929) (lf 3457325)) (node (node (lf 55528894308389) (lf 1135007169977909302) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 1022431476971077688) (lf 14161633475) (lf 14161633475)) (lf 909355) (lf 3424615))) (node (node (node (lf 1812045835) (lf 119855827861588) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511141) (lf 112157702914124) (lf 103915728511141) (lf 103915728511141)) (node (lf 13624729743) (lf 7305658333195195957270) (lf 13624729743) (lf 13624729743)) (lf 7852564533)) (node (node (lf 12013723795) (lf 810742496564248620) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1022401787203895308) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509721) (lf 7674674293757002055728) (lf 123709622509721) (lf 123709622509721)) (lf 3260675)) (node (node (lf 12684894363) (lf 125356405981236) (lf 12684894363) (lf 12684894363)) (node (lf 105015911211163) (lf 1022413883174158368) (lf 105015911211163) (lf 105015911211163)) (lf 811043) (lf 3309881)) (node (node (lf 1368103) (lf 9298140900131284402234) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 103360737558588) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7584194661) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 983124) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 1044959922079203408) (lf 7047159881) (lf 7047159881)) (lf 7449927727)) (node (node (lf 11611021453) (lf 98966650617908) (lf 11611021453) (lf 11611021453)) (node (lf 91277957943850287122169894) (lf 1135019264605880396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 1153011675298037792) (lf 5839167571) (lf 5839167571)) (lf 16577781943)) (node (node (lf 6715326495144419672198) (lf 9298077842039919706156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 1022405085873045518) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020317460381850) (lf 140749300285488) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293455)) (node (node (lf 855771900802187414) (lf 102266795671606) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1135011022429913260) (lf 1022431475628900388) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 108203214782563847118798918) (lf 3342663))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 138553095848026) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 7231916387398939181068) (lf 13758980235) (lf 13758980235)) (lf 974899)) (node (node (lf 1187857) (lf 1294448) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 8053981268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106488855) (lf 936836689732173856) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347516)) (node (node (lf 1777817) (lf 8264979110216524578862) (lf 1777817) (lf 1777817)) (node (lf 135802505322647) (lf 1022405086409916438) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 8560181070686570725444) (lf 69825498701911) (lf 69825498701911)) (lf 3326241)) (node (node (lf 15100813465) (lf 9298077847537477845046) (lf 15100813465) (lf 15100813465)) (node (lf 860289795624386718) (lf 1022431476434206768) (lf 860289795624386718) (lf 860289795624386718)) (lf 66528037642281) (lf 3277149))) (node (node (node (lf 1253511) (lf 16912449543) (lf 1253511) (lf 1253511)) (node (lf 6862972516324592599178) (lf 139653412798566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 6789194530728616263694) (lf 130306155323533) (lf 130306155323533)) (lf 1859763)) (node (node (lf 11879456909) (lf 119857371545690) (lf 11879456909) (lf 11879456909)) (node (lf 97318323159184) (lf 1035951067114553440) (lf 97318323159184) (lf 97318323159184)) (node (lf 1108003719927611542) (lf 6789194543922755797030) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153061709118619886)) (node (node (lf 14698111123) (lf 8265123225404600696878) (lf 14698111123) (lf 14698111123)) (node (lf 101717040857256) (lf 1022408385213284378) (lf 101717040857256) (lf 101717040857256)) (lf 123709622460577) (lf 3522863)) (node (node (lf 88255274414891845003001860) (lf 119859250413626) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 124806918553656) (lf 55531042086981) (lf 55531042086981)) (lf 1958125) (lf 3228009))) (node (node (node (lf 11476770955) (lf 117655797940229) (lf 11476770955) (lf 11476770955)) (node (lf 130304812916909) (lf 963882478497087564) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071971074081079438) (lf 7231952421693516349462) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16443547829)) (node (node (lf 1482899) (lf 7896026213243641315372) (lf 1482899) (lf 1482899)) (node (lf 33538930286629) (lf 792710506875322380) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311374549144) (lf 1153022671488221232) (lf 119311374549144) (lf 119311374549144)) (lf 3178761)) (node (node (lf 1319053) (lf 138550545711156) (lf 1319053) (lf 1319053)) (node (lf 9224218816401005428890) (lf 1022424878290599968) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1859747) (lf 3440955)) (node (node (lf 88859811084653856798556166) (lf 13690896460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430052551) (lf 140750105632828) (lf 14430052551) (lf 14430052551)) (lf 8389501029) (lf 3424627)))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 123159664394326) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 140751984681048) (lf 15638012103) (lf 15638012103)) (lf 16040911023)) (node (node (lf 1171471) (lf 1026920781202620470) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 1026940568519524436) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 7674638256163890004000) (lf 14430134467) (lf 14430134467)) (lf 13872496543863466164280)) (node (node (lf 2214797335) (lf 8265123224305089069100) (lf 2214797335) (lf 2214797335)) (node (lf 31339772698647) (lf 1022418280012775438) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402715) (lf 1153029269094957112) (lf 8389402715) (lf 8389402715)) (lf 3227927)) (node (node (lf 1318945) (lf 112162400469046) (lf 1318945) (lf 1318945)) (node (lf 69823216705583) (lf 1022418281623388198) (lf 69823216705583) (lf 69823216705583)) (lf 128108608413863) (lf 3260753))) (node (node (node (lf 1630343) (lf 1106004) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 15033303136) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 1153018271025725452) (lf 14698504387) (lf 14698504387)) (lf 2023669)) (node (node (lf 5435957263) (lf 112160789921868) (lf 5435957263) (lf 5435957263)) (node (lf 62125695688745) (lf 9298194958719975735382) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441748167) (lf 1153040262600785952) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609606975724)) (node (node (lf 1269787) (lf 117659421818926) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1022418280549646358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 1153049061244076102) (lf 1843297) (lf 1843297)) (lf 3309861)) (node (node (lf 11208532131) (lf 963870383869182006) (lf 11208532131) (lf 11208532131)) (node (lf 1144019320927797406) (lf 124806381682736) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1049465172316979368) (lf 3318163))) (node (node (node (lf 1384593) (lf 17046757502) (lf 1384593) (lf 1384593)) (node (lf 33538393350157) (lf 16912449656) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062963875027697804) (lf 1153018271159943182) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8389599349)) (node (node (lf 14027202705) (lf 1035953269224816740) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 1135032458745413732) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 1153022670817132582) (lf 66526963769431) (lf 66526963769431)) (lf 1148555360443678910)) (node (node (lf 102815008776339) (lf 9298194936729743179822) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716906541208) (lf 1022421579353014298) (lf 101716906541208) (lf 101716906541208)) (lf 123709555343520) (lf 3473717)) (node (node (lf 99517413531813) (lf 12483166266) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 855787289937690684) (lf 125907840311491) (lf 125907840311491)) (lf 1958115) (lf 3391851))) (node (node (node (lf 13624270987) (lf 1135030260460388448) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 981896876469731404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 8560262110191096102934) (lf 1712209) (lf 1712209)) (lf 8121147495)) (node (node (lf 10256632912558071889926) (lf 837764094328520748) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740197) (lf 1022420478901846028) (lf 101716973740197) (lf 101716973740197)) (node (lf 6376087627) (lf 8560145030894435418160) (lf 6376087627) (lf 6376087627)) (lf 3293449)) (node (node (lf 103364831690892) (lf 8265060178308352278580) (lf 103364831690892) (lf 103364831690892)) (node (lf 68723570860085) (lf 1022435873407041568) (lf 68723570860085) (lf 68723570860085)) (lf 107598678076773038304280612) (lf 3547567)) (node (node (lf 100617059377319) (lf 125358016593996) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503909063) (lf 1022425980218163268) (lf 15503909063) (lf 15503909063)) (lf 8389500973) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 139651667968076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973286983) (lf 140752723673156) (lf 5973286983) (lf 5973286983)) (lf 16980484269)) (node (node (lf 9887652990688889487364) (lf 126452897874022) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 8486529206778466173004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432081) (lf 6789194537325686030362) (lf 14027432081) (lf 14027432081)) (lf 8523800631)) (node (node (lf 118207768879251) (lf 123156845821996) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859493557) (lf 1022435872064864268) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232909905947) (lf 936845485825196080) (lf 52232909905947) (lf 52232909905947)) (lf 3260685)) (node (node (lf 105014166282391) (lf 98964100251700) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685107373) (lf 140752723378208) (lf 12685107373) (lf 12685107373)) (lf 9003074085041039229124) (lf 3293509))) (node (node (node (lf 106501) (lf 119857371365383) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 138552827412566) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 1153006176397639692) (lf 15638077641) (lf 15638077641)) (lf 62129454063665)) (node (node (lf 10671497359) (lf 13691502668) (lf 10671497359) (lf 10671497359)) (node (lf 96218744414351) (lf 1135030259721961556) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973385299) (lf 8560118000500578123808) (lf 5973385299) (lf 5973385299)) (lf 1007675)) (node (node (lf 5973155865) (lf 1035922479812231212) (lf 5973155865) (lf 5973155865)) (node (lf 101717107957911) (lf 1022431474152505358) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402709) (lf 1153030368875036732) (lf 8389402709) (lf 8389402709)) (lf 3244315)) (node (node (lf 1297089471455625232) (lf 125356540198966) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911243935) (lf 1022435873809694758) (lf 105015911243935) (lf 105015911243935)) (lf 9076843046387410583718) (lf 3227993))) (node (node (node (lf 335889) (lf 15033491552) (lf 335889) (lf 335889)) (node (lf 12550774955) (lf 15301738596) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1153029266142167052) (lf 44535388872717) (lf 44535388872717)) (lf 2023651)) (node (node (lf 5436088337) (lf 123155906297940) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795094032) (lf 9371954915616207143002) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118211661586583) (lf 6789194542823244169252) (lf 118211661586583) (lf 118211661586583)) (lf 2089087)) (node (node (lf 1270064576834265106) (lf 11677859886) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 66524279136281) (lf 1022431474689376278) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690018337) (lf 1153049062452035672) (lf 53332690018337) (lf 53332690018337)) (lf 3309863)) (node (node (lf 12013887651) (lf 1026920778652483638) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 1022421581366280248) (lf 13624713411) (lf 13624713411)) (lf 893027) (lf 3457381))) (node (node (node (lf 900812294652559494) (lf 1035940073541779532) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 97318390292621) (lf 1008918473160163404) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730823) (lf 8560009908611962896406) (lf 16040730823) (lf 16040730823)) (lf 8389566549)) (node (node (lf 1466515) (lf 783720898799976492) (lf 1466515) (lf 1466515)) (node (lf 12550856883) (lf 138001326563388) (lf 12550856883) (lf 12550856883)) (node (lf 103972048137830297584074776) (lf 1153040263003439142) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17249042656)) (node (node (lf 8043618172539877081226) (lf 117659824472116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550600218) (lf 1044959918455324698) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 827491) (lf 3211577)) (node (node (lf 1026919682362613922) (lf 963872580610719802) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 125358017388738) (lf 1022431477239513148) (lf 125358017388738) (lf 125358017388738)) (lf 1663147) (lf 3408241)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 15301640276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 1044959921408114758) (lf 7047028805) (lf 7047028805)) (lf 8523751535)) (node (node (lf 9887797121270329483268) (lf 95668115505198) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189316623) (lf 9298194953222417596492) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556881) (lf 1153035864151556122) (lf 123709085556881) (lf 123709085556881)) (lf 17114783959)) (node (node (lf 118208171532435) (lf 11543707692) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 140754333827084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 137453652033738) (lf 8560262124484747264048) (lf 137453652033738) (lf 137453652033738)) (lf 3211535)) (node (node (lf 105014032031887) (lf 1026919679140855860) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 1022421580024102948) (lf 139100905971885) (lf 139100905971885)) (lf 9003074083391570215076) (lf 3227975))) (node (node (node (lf 122887) (lf 12080701492) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 126458467762266) (lf 11879653541) (lf 11879653541)) (node (lf 1679563) (lf 8560009903114404757516) (lf 1679563) (lf 1679563)) (lf 974965)) (node (node (lf 11745222795) (lf 15033679968) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715651750) (lf 126451354222676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 882793494203629600) (lf 1761367) (lf 1761367)) (lf 2056379)) (node (node (lf 14563877015) (lf 8264961095818015064110) (lf 14563877015) (lf 14563877015)) (node (lf 105015642841239) (lf 140752723230734) (lf 105015642841239) (lf 105015642841239)) (node (lf 1567320846488993868) (lf 140750105591868) (lf 1567320846488993868) (lf 1567320846488993868)) (lf 3244321)) (node (node (lf 15100813471) (lf 138550679928886) (lf 15100813471) (lf 15100813471)) (node (lf 140200551833775) (lf 846773493613166640) (lf 140200551833775) (lf 140200551833775)) (lf 66527500755045) (lf 3391835))) (node (node (node (lf 598057) (lf 1106032) (lf 598057) (lf 598057)) (node (lf 11745452171) (lf 15435956326) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 6493974567954688507918) (lf 114912724082829) (lf 114912724082829)) (lf 2056403)) (node (node (lf 11879456911) (lf 117658348290134) (lf 11879456911) (lf 11879456911)) (node (lf 97318457409704) (lf 1135026961187274842) (lf 97318457409704) (lf 97318457409704)) (node (lf 1108004270019068054) (lf 1153022670682914852) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 115457101795695841518534718)) (node (node (lf 12550660251) (lf 9298077843139431333934) (lf 12550660251) (lf 12550660251)) (node (lf 11511308765289750265880) (lf 140752723296278) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6510223393) (lf 3522861)) (node (node (lf 55528894341157) (lf 112162668904506) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 972878681226281016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811083) (lf 3457383))) (node (node (node (lf 1812062219) (lf 138547525812308) (lf 1812062219) (lf 1812062219)) (node (lf 97318390243469) (lf 112158239785036) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040648847) (lf 6789194535126662774806) (lf 16040648847) (lf 16040648847)) (lf 7852433461)) (node (node (lf 14161207443) (lf 6863008545114027376684) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1022405085738827788) (lf 12550824083) (lf 12550824083)) (node (lf 123159866687688) (lf 7969822198936891752496) (lf 123159866687688) (lf 123159866687688)) (lf 3293443)) (node (node (lf 1269901) (lf 126455917625396) (lf 1269901) (lf 1269901)) (node (lf 9224227824150620029098) (lf 1022418281220735008) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1876195) (lf 3326265)) (node (node (lf 56628540153895) (lf 9371954898024021098554) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736542807803314182) (lf 124807186989116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 8389533805) (lf 3539313)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 16912449620) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 140752723771472) (lf 13490512069) (lf 13490512069)) (lf 8523735087)) (node (node (lf 13758505101) (lf 837769596852715574) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943850287122169870) (lf 981902372551442516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107603027) (lf 6789194540624220913696) (lf 6107603027) (lf 6107603027)) (lf 16577650871)) (node (node (lf 7895918115861830975622) (lf 981879282807242796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772796951) (lf 1022407284896333838) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126020317460381850) (lf 1153049059767681072) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326223)) (node (node (lf 855771900802187406) (lf 8043618185729653817398) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564735) (lf 124805576376356) (lf 1564735) (lf 1564735)) (lf 108203214782563847118798886) (lf 3178833))) (node (node (node (lf 1171591) (lf 13691314252) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 139652607492186) (lf 15637815465) (lf 15637815465)) (node (lf 1663171) (lf 7674638245168773726220) (lf 1663171) (lf 1663171)) (lf 811091)) (node (node (lf 1140973581) (lf 1294456) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 138546787582036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232641372183) (lf 8560226086891635212320) (lf 52232641372183) (lf 52232641372183)) (lf 141304224719085)) (node (node (lf 12416458905) (lf 9297996778346138517550) (lf 12416458905) (lf 12416458905)) (node (lf 135801968320663) (lf 1022407285433204758) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 936856480941473860) (lf 69825364451415) (lf 69825364451415)) (lf 3178789)) (node (node (lf 15100813457) (lf 981884780365381686) (lf 15100813457) (lf 15100813457)) (node (lf 1144019321196298414) (lf 972874283179769904) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 108807751456828358694338600) (lf 3162463))) (node (node (node (lf 1384583) (lf 16912539772) (lf 1384583) (lf 1384583)) (node (lf 1417261) (lf 983152) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697860) (lf 7674638246268285353998) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1728691)) (node (node (lf 14026940557) (lf 1135026963469008986) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1035953266674679908) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8560081975002093977638) (lf 1777753) (lf 1777753)) (lf 9445881521099734106302)) (node (node (lf 12550627467) (lf 981880383795314734) (lf 12550627467) (lf 12550627467)) (node (lf 101717040857240) (lf 792718203456716826) (lf 101717040857240) (lf 101717040857240)) (lf 141302345441441) (lf 3244337)) (node (node (lf 95119098552483) (lf 123157785346106) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926090784102505085681668) (lf 1044959920468590648) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1941731) (lf 3260777))) (node (node (node (lf 13624254603) (lf 1008926172358901850) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 8265123241897275113548) (lf 130304007577741) (lf 130304007577741)) (node (lf 130855844003982) (lf 7674674279463350894614) (lf 130855844003982) (lf 130855844003982)) (lf 138554908639412)) (node (node (lf 1482905) (lf 8043600165833586163756) (lf 1482905) (lf 1482905)) (node (lf 93091568025198314593337380) (lf 1022413881831981068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008925627905540248) (lf 1153024870511509552) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211529)) (node (node (lf 1548449) (lf 139650057355316) (lf 1548449) (lf 1548449)) (node (lf 9224227823600260169882) (lf 1022425977802244128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1876069) (lf 3473723)) (node (node (lf 88859811120682653817520134) (lf 117661435084876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430036163) (lf 140754334220348) (lf 14430036163) (lf 14430036163)) (lf 7315693645) (lf 3473779)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 125358687682646) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 140752723837016) (lf 14027399365) (lf 14027399365)) (lf 2089199)) (node (node (lf 1215980696489771014) (lf 12483543098) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 97318524477583) (lf 1035947767908483156) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 7969786161343779700768) (lf 14430134419) (lf 14430134419)) (lf 13872496543863466033208)) (node (node (lf 3825410071) (lf 981879284283686956) (lf 3825410071) (lf 3825410071)) (node (lf 34638307680295) (lf 846754801915494414) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107603021) (lf 7969930289725995352120) (lf 6107603021) (lf 6107603021)) (lf 3277079)) (node (node (lf 158331889188880) (lf 12214501430) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216672815) (lf 846767996055027750) (lf 69823216672815) (lf 69823216672815)) (lf 131407143297191) (lf 3342673))) (node (node (node (lf 139271) (lf 14362402902) (lf 139271) (lf 139271)) (node (lf 3959791659) (lf 15033368672) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 1153024868095590412) (lf 14698504331) (lf 14698504331)) (lf 2056437)) (node (node (lf 2214731789) (lf 963882481047224396) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688721) (lf 1135024762163953750) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441748119) (lf 1044923081460269088) (lf 119311441748119) (lf 119311441748119)) (lf 9445872513900345131196)) (node (node (lf 50031738707987) (lf 119858445107246) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 846759199962005526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338137) (lf 972891875030270032) (lf 6510338137) (lf 6510338137)) (lf 3162407)) (node (node (lf 11476967587) (lf 8265123229802647207990) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1044959919931719728) (lf 1597507) (lf 1597507)) (lf 1049465172316979368) (lf 3342687))) (node (node (node (lf 1646737) (lf 112155823800327) (lf 1646737) (lf 1646737)) (node (lf 33538124849165) (lf 17046683768) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062962225558880396) (lf 1153024868229808142) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121131109)) (node (node (lf 1204243) (lf 125354929750116) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 1135033558256975974) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769429) (lf 8560136018197622521894) (lf 66526963769429) (lf 66526963769429)) (lf 141304359002337)) (node (node (lf 120407194820755) (lf 100067638165556) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 1022424877887946778) (lf 1531963) (lf 1531963)) (lf 140752589619360) (lf 3359031)) (node (node (lf 125905692598437) (lf 12483231802) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 882808887701962812) (lf 125907840344261) (lf 125907840344261)) (lf 1958091) (lf 3441003))) (node (node (node (lf 11476885643) (lf 1035953267681312868) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 981896877006602316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 1153049058022850582) (lf 62128917192781) (lf 62128917192781)) (lf 8121147479)) (node (node (lf 10256777027746147745798) (lf 112161729380396) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622771) (lf 1022421578413490188) (lf 12416622771) (lf 12416622771)) (node (lf 6376087579) (lf 1153025970023153712) (lf 6376087579) (lf 6376087579)) (lf 3326217)) (node (node (lf 88521357615255) (lf 918833287546896436) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 87967574769696) (lf 68723570860077) (lf 68723570860077)) (lf 107598678076771388835266596) (lf 3178821)) (node (node (lf 100617059360931) (lf 126457528238156) (lf 100617059360931) (lf 100617059360931)) (node (lf 8486466154191170060422) (lf 1022431477776384068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980484325) (lf 3408249))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 14362001492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 1022431477910601798) (lf 7047028807) (lf 7047028807)) (lf 15906480301)) (node (node (lf 9887797105876965343236) (lf 1135033558995271782) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 9298185946023162839116) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 7969786158045244817434) (lf 15101206729) (lf 15101206729)) (lf 7986798679)) (node (node (lf 100615985504407) (lf 125355869110316) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622757) (lf 124803965763596) (lf 12416622757) (lf 12416622757)) (node (lf 52232909840411) (lf 8560226095687728234544) (lf 52232909840411) (lf 52232909840411)) (lf 3293453)) (node (node (lf 105014166282383) (lf 1144013269855010868) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021037) (lf 1022408385884373028) (lf 139100906021037) (lf 139100906021037)) (lf 9003074085041039229092) (lf 3342661))) (node (node (node (lf 303109) (lf 11677319173) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 139652339056726) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 6493974566855176880140) (lf 15638143177) (lf 15638143177)) (lf 13577312605488510992464)) (node (node (lf 11745239183) (lf 1294420) (lf 11745239183) (lf 11745239183)) (node (lf 105015105904783) (lf 1035953265466703956) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972369477) (lf 7674692299359418548256) (lf 48933972369477) (lf 48933972369477)) (lf 2072827)) (node (node (lf 1253527) (lf 98967723868206) (lf 1253527) (lf 1253527)) (node (lf 105015777091735) (lf 1022435872199081998) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389402701) (lf 7969930291925018607676) (lf 8389402701) (lf 8389402701)) (lf 3277083)) (node (node (lf 1297089471455625232) (lf 126456051843126) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866543) (lf 124805710594086) (lf 140200551866543) (lf 140200551866543)) (lf 9076870067985174806694) (lf 3277145))) (node (node (node (lf 598033) (lf 15301927012) (lf 598033) (lf 598033)) (node (lf 11611234443) (lf 15301804132) (lf 11611234443) (lf 11611234443)) (node (lf 5436448781) (lf 936825694615896076) (lf 5436448781) (lf 5436448781)) (lf 2023635)) (node (node (lf 5436219409) (lf 138549069316180) (lf 5436219409) (lf 5436219409)) (node (lf 97318524526761) (lf 8486529214475047567450) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804116066455) (lf 8560081973902582349860) (lf 135804116066455) (lf 135804116066455)) (lf 14093884496544902529118)) (node (node (lf 1270064576834265098) (lf 11677925422) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 66524279119897) (lf 1022435872735952918) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332689952801) (lf 140753058463838) (lf 53332689952801) (lf 53332689952801)) (lf 3326247)) (node (node (lf 8338730055520019054755) (lf 1035927977907241014) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1022424879901212728) (lf 14161584323) (lf 14161584323)) (lf 892971) (lf 3359079))) (node (node (node (lf 1138699) (lf 1135019265344110668) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1026932871938080844) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027382927) (lf 6789140491931134230550) (lf 14027382927) (lf 14027382927)) (lf 8389566517)) (node (node (lf 1728659) (lf 6715425585324827770924) (lf 1728659) (lf 1728659)) (node (lf 12282388643) (lf 1022395190134030348) (lf 12282388643) (lf 12282388643)) (node (lf 103972048137830297449857048) (lf 1044926379995152422) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3162371)) (node (node (lf 1319067) (lf 119858847760436) (lf 1319067) (lf 1319067)) (node (lf 94905178115550791936065562) (lf 1022407286104293408) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 843875) (lf 3227961)) (node (node (lf 1026919682631049378) (lf 981886979388637242) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125358017413317) (lf 972880880249536572) (lf 125358017413317) (lf 125358017413317)) (lf 9224444023323630321834) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 15435874388) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 1022435876628267088) (lf 5973352521) (lf 5973352521)) (lf 7584210991)) (node (node (lf 11610988683) (lf 981880386882322478) (lf 11610988683) (lf 11610988683)) (node (lf 34637904994319) (lf 112158240014412) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008921229187940496) (lf 1153049058291286042) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114783927)) (node (node (lf 118209782145171) (lf 138550008840236) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 1022399588314824718) (lf 1499191) (lf 1499191)) (node (lf 137453652033690) (lf 1153040263674527792) (lf 137453652033690) (lf 137453652033690)) (lf 3244303)) (node (node (lf 105014031999119) (lf 9371972909123995729972) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091061) (lf 1022424878559035428) (lf 16980091061) (lf 16980091061)) (lf 1892455) (lf 3260743))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 14630649946) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 1153011673955860492) (lf 13758980291) (lf 13758980291)) (lf 958515)) (node (node (lf 11745353871) (lf 15302115428) (lf 11745353871) (lf 11745353871)) (node (lf 8781442908838841073806) (lf 126451891093588) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775721031) (lf 8560181050895361425440) (lf 52232775721031) (lf 52232775721031)) (lf 2072701)) (node (node (lf 1319065) (lf 9297978763947629002798) (lf 1319065) (lf 1319065)) (node (lf 100617327796375) (lf 140754333843470) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 1153049060572987452) (lf 53332690034775) (lf 53332690034775)) (lf 3277089)) (node (node (lf 123705863954585) (lf 139650191573046) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200551833759) (lf 1022424879364341808) (lf 140200551833759) (lf 140200551833759)) (lf 66528037642343) (lf 3195229))) (node (node (node (lf 79791760605869320014184452) (lf 1106040) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 15436021862) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 7674566188674247294990) (lf 130306155323589) (lf 130306155323589)) (lf 2056371)) (node (node (lf 14026940559) (lf 1008926173902405722) (lf 14026940559) (lf 14026940559)) (node (lf 97318457409680) (lf 8486529217773582450784) (lf 97318457409680) (lf 97318457409680)) (node (lf 9076770979996205891734) (lf 1153024869706203172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304358953151)) (node (node (lf 14698143899) (lf 95665028497454) (lf 14698143899) (lf 14698143899)) (node (lf 101717107974313) (lf 1022405086678351898) (lf 101717107974313) (lf 101717107974313)) (lf 53332287299617) (lf 3359023)) (node (node (lf 88253503491431971867082756) (lf 12482936890) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1022435875017654328) (lf 1613893) (lf 1613893)) (lf 811051) (lf 3539303))) (node (node (node (lf 9597722763) (lf 1026938371845161046) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 1135019264605585484) (lf 130304007577765) (lf 130304007577765)) (node (lf 130855844004038) (lf 1153018271696814102) (lf 130855844004038) (lf 130855844004038)) (lf 16980549861)) (node (node (lf 14161240211) (lf 100067101294636) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 1022407284762116108) (lf 1482805) (lf 1482805)) (node (lf 1008925627905540248) (lf 828759094768107568) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3416479)) (node (node (lf 1548443) (lf 12080513076) (lf 1548443) (lf 1548443)) (node (lf 9224227824150620029082) (lf 846764697520144416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892579) (lf 3359035)) (node (node (lf 56628540203047) (lf 8486529196882861523002) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 1044938474623098940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584194637) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 17046683732) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 124809066037336) (lf 14027399367) (lf 14027399367)) (lf 17114718439)) (node (node (lf 13758734477) (lf 12215107638) (lf 13758734477) (lf 13758734477)) (node (lf 91277957943849737030778894) (lf 1135024762163740756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107619411) (lf 6936768493214165762080) (lf 6107619411) (lf 6107619411)) (lf 66527500640313)) (node (node (lf 7896026202252887867526) (lf 1008900880974118956) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638441930791) (lf 1022408384407977998) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510305365) (lf 1153024871048380472) (lf 6510305365) (lf 6510305365)) (lf 3162391)) (node (node (lf 855771900802154638) (lf 8264979114614571089974) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576148527) (lf 1044959919126413348) (lf 34638576148527) (lf 34638576148527)) (lf 131407277777063) (lf 3211601))) (node (node (node (lf 1237127) (lf 688133) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 125359358771296) (lf 15637881001) (lf 15637881001)) (node (lf 1794251) (lf 7969786150348663422988) (lf 1794251) (lf 1794251)) (lf 811059)) (node (node (lf 2214731791) (lf 16912728188) (lf 2214731791) (lf 2214731791)) (node (lf 1450033) (lf 8486529212276024311894) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1153035864554209312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304224719037)) (node (node (lf 14563942553) (lf 112161863598126) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651925158) (lf 1022408384944848918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1576312652513886294) (lf 1153035866970128452) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3195173)) (node (node (lf 1008894837821472912) (lf 1035927976699134006) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1144019321196298398) (lf 1022435874480783408) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 128108541542600) (lf 3244383))) (node (node (node (lf 1646727) (lf 17046683653) (lf 1646727) (lf 1646727)) (node (lf 33538393350181) (lf 16912449648) (lf 33538393350181) (lf 33538393350181)) (node (lf 936861435992506508) (lf 7969786151448175050766) (lf 936861435992506508) (lf 936861435992506508)) (lf 9224480056518695862450)) (node (node (lf 11879587985) (lf 1026943870946803808) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 9298194966416557129828) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 1153018272770555942) (lf 53332287348821) (lf 53332287348821)) (lf 1153061709118619838)) (node (node (lf 14698111115) (lf 9298140893534214635566) (lf 14698111115) (lf 14698111115)) (node (lf 833265998702641304) (lf 846761398985261082) (lf 833265998702641304) (lf 833265998702641304)) (lf 141302345375905) (lf 3309873)) (node (node (lf 99517413499043) (lf 125356808634426) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 140749837197368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941707) (lf 3309929))) (node (node (node (lf 10403045515) (lf 1135026961925505114) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 8412697194487219961932) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855843971214) (lf 8560117995003019984918) (lf 130855843971214) (lf 130855843971214)) (lf 2023543)) (node (node (lf 12080840850) (lf 8486322023603420708908) (lf 12080840850) (lf 12080840850)) (node (lf 11363716799950966136882) (lf 792710508485935116) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123159866572952) (lf 7969849220534656024624) (lf 123159866572952) (lf 123159866572952)) (lf 3227913)) (node (node (lf 12684894349) (lf 918833285667848244) (lf 12684894349) (lf 12684894349)) (node (lf 1548349) (lf 936836690067718176) (lf 1548349) (lf 1548349)) (lf 57731139018789) (lf 3522875)) (node (node (lf 88859811120685952419553286) (lf 119860458373196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503777987) (lf 1022431477373730878) (lf 15503777987) (lf 15503777987)) (lf 7315693613) (lf 3539315)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 3825606697) (lf 126458199326806) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 127558583386206) (lf 14564270277) (lf 14564270277)) (lf 17114718383)) (node (node (lf 9961448974183116652550) (lf 918836589168787514) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 119854821228628) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569923) (lf 792721501656055840) (lf 14698569923) (lf 14698569923)) (lf 1024123)) (node (node (lf 5972893719) (lf 9298140892434703007788) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 1022420479036063758) (lf 34638307581975) (lf 34638307581975)) (node (lf 8389353557) (lf 1153040264211398712) (lf 8389353557) (lf 8389353557)) (lf 3326231)) (node (node (lf 1297089471455625232) (lf 117659958689846) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911309487) (lf 1022424878693253158) (lf 105015911309487) (lf 105015911309487)) (lf 9076870068535266394310) (lf 3424599))) (node (node (node (lf 204807) (lf 14630838362) (lf 204807) (lf 204807)) (node (lf 3959808043) (lf 138553498501216) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 7674728317161321299980) (lf 1679437) (lf 1679437)) (lf 2007267)) (node (node (lf 3288473613) (lf 981896879556739148) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672361) (lf 8412724223781565628506) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 140748226543648) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609606975676)) (node (node (lf 50031738707979) (lf 123156980039726) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515577) (lf 1022420479572934678) (lf 1515577) (lf 1515577)) (node (lf 6510338129) (lf 140751447769168) (lf 6510338129) (lf 6510338129)) (lf 3211559)) (node (node (lf 12013838499) (lf 8486484158687564480566) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 140754334122032) (lf 4765294659) (lf 4765294659)) (lf 128108541313192) (lf 3375461))) (node (node (node (lf 1384601) (lf 963882479503720524) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 139654889193596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062963875027648652) (lf 6493974572352735019030) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8121131093)) (node (node (lf 1812127763) (lf 126454441377894) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 1135033558257041510) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865737) (lf 1153024869840420902) (lf 66526426865737) (lf 66526426865737)) (lf 17249059068)) (node (node (lf 102815008776331) (lf 102266661453876) (lf 102815008776331) (lf 102815008776331)) (node (lf 34638710399027) (lf 1022425977399590938) (lf 34638710399027) (lf 34638710399027)) (lf 140752589553824) (lf 3424567)) (node (node (lf 125906229502117) (lf 138550948364346) (lf 125906229502117) (lf 125906229502117)) (node (lf 112163609419970) (lf 1022424880169648188) (lf 112163609419970) (lf 112163609419970)) (lf 1958059) (lf 3457387))) (node (node (node (lf 13624369291) (lf 125353386180708) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 9298140910026889052236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632368042000) (lf 7231844337501482516506) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8121147447)) (node (node (lf 84023517546404981246148614) (lf 11543412780) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685058227) (lf 1022424876948422668) (lf 12685058227) (lf 12685058227)) (node (lf 6107586635) (lf 882802290296651824) (lf 6107586635) (lf 6107586635)) (lf 3178765)) (node (node (lf 88521357615247) (lf 9298077846437966217268) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810925) (lf 124805307940896) (lf 68723570810925) (lf 68723570810925)) (lf 130307766132933) (lf 3195205)) (node (node (lf 127005338427555) (lf 13691125836) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 1022435875822960708) (lf 1646665) (lf 1646665)) (lf 15906676941) (lf 3424633))))) (node (node (node (node (node (lf 548871) (lf 3375485) (lf 548871) (lf 548871)) (node (lf 8486322021408760414342) (lf 14630469716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416069) (lf 1022435875957178438) (lf 5436416069) (lf 5436416069)) (lf 1957999)) (node (node (lf 81000834017446539126980612) (lf 11544018988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 1035940071998275660) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206673) (lf 1153018271965249562) (lf 15101206673) (lf 15101206673)) (lf 7986798647)) (node (node (lf 118209782161559) (lf 126455380754476) (lf 118209782161559) (lf 118209782161559)) (node (lf 16443187381) (lf 1044959917515800588) (lf 16443187381) (lf 16443187381)) (node (lf 50033349713947) (lf 1153035865627951152) (lf 50033349713947) (lf 50033349713947)) (lf 3326221)) (node (node (lf 87421577519247) (lf 8265123228703135580212) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091067) (lf 1022418281489170468) (lf 16980091067) (lf 16980091067)) (lf 8707908163813707907236) (lf 3162439))) (node (node (node (lf 565253) (lf 11677319175) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 123159932829786) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 7231844329804901122060) (lf 1663051) (lf 1663051)) (lf 13577312605488510992432)) (node (node (lf 96217938911371) (lf 14362591318) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 125351842578516) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704933445) (lf 7969840204539308245024) (lf 5704933445) (lf 5704933445)) (lf 2089211)) (node (node (lf 10805780631) (lf 8412526041208705155118) (lf 10805780631) (lf 10805780631)) (node (lf 101717107859607) (lf 124804099981326) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389304397) (lf 1153035866433257532) (lf 8389304397) (lf 8389304397)) (lf 3178785)) (node (node (lf 10805829785) (lf 12214730806) (lf 10805829785) (lf 10805829785)) (node (lf 140200551866527) (lf 1044959919260631078) (lf 140200551866527) (lf 140200551866527)) (lf 1908841) (lf 3342681))) (node (node (node (lf 335897) (lf 15435874309) (lf 335897) (lf 335897)) (node (lf 11745452195) (lf 138553766936676) (lf 11745452195) (lf 11745452195)) (node (lf 5167947789) (lf 1153035863212032012) (lf 5167947789) (lf 5167947789)) (lf 2023603)) (node (node (lf 9731956877) (lf 981902377114878038) (lf 9731956877) (lf 9731956877)) (node (lf 97318524526737) (lf 9298185953719744233562) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108004270019068102) (lf 1153018272636338212) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 14093884496544902529086)) (node (node (lf 10671579283) (lf 138550143057966) (lf 10671579283) (lf 10671579283)) (node (lf 11511025036863824265240) (lf 124804636852246) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 6510288977) (lf 3440941)) (node (node (lf 1351717) (lf 9298194941127789690934) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1022425979412856888) (lf 14161600707) (lf 14161600707)) (lf 909411) (lf 3408231))) (node (node (node (lf 1006739467) (lf 117656804573268) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059277) (lf 1035940071327039564) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730767) (lf 1153011674626949142) (lf 16040730767) (lf 16040730767)) (lf 7852564565)) (node (node (lf 10403111059) (lf 98967589650476) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1022399588180606988) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509769) (lf 7231952435987167510576) (lf 123709622509769) (lf 123709622509769)) (lf 3195139)) (node (node (lf 10805797005) (lf 123157382692916) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124557991190806554) (lf 1022408385615937568) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 811075) (lf 3277113)) (node (node (lf 1026919682631073957) (lf 8265123232001670463546) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1630279) (lf 1022435875286089788) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 917588) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 124808529166416) (lf 7047094345) (lf 7047094345)) (lf 8523735143)) (node (node (lf 13758472331) (lf 12080889908) (lf 13758472331) (lf 13758472331)) (node (lf 34637770711055) (lf 1135019264605814860) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 6493992592248802672672) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 118209782210711) (lf 139649520484396) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638441930803) (lf 1022401787338113038) (lf 34638441930803) (lf 34638441930803)) (node (lf 137453651968154) (lf 1044931877553291312) (lf 137453651968154) (lf 137453651968154)) (lf 3260687)) (node (node (lf 720663361889681550) (lf 1135006070466281524) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 16980091053) (lf 1022425978070679588) (lf 16980091053) (lf 16980091053)) (lf 57731273252903) (lf 3293511))) (node (node (node (lf 319495) (lf 1035927978913873974) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 14630715482) (lf 15637749925) (lf 15637749925)) (node (lf 14698520779) (lf 6789194529629104635916) (lf 14698520779) (lf 14698520779)) (lf 974947)) (node (node (lf 6420178585566483398790) (lf 15436333158) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 1135033558256894036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775720983) (lf 7969930276531855818784) (lf 52232775720983) (lf 52232775720983)) (lf 8389500989)) (node (node (lf 1515673) (lf 102266258800686) (lf 1515673) (lf 1515673)) (node (lf 105015642742935) (lf 1022401787874983958) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 8560172060188781084734) (lf 69825498701915) (lf 69825498701915)) (lf 3293473)) (node (node (lf 123705863954577) (lf 8486421108292781178934) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551768223) (lf 1022425978875985968) (lf 140200551768223) (lf 140200551768223)) (lf 66528037642341) (lf 3244381))) (node (node (node (lf 1187975) (lf 16912449541) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 138553901154406) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 1153011674090078222) (lf 114912724033677) (lf 114912724033677)) (lf 1859795)) (node (node (lf 10805715085) (lf 1026940572411920474) (lf 10805715085) (lf 10805715085)) (node (lf 97318457376912) (lf 1026943867859796064) (lf 97318457376912) (lf 97318457376912)) (node (lf 1108004270018969750) (lf 1153035864822644772) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304358887615)) (node (node (lf 12550627475) (lf 9298122879135705120814) (lf 12550627475) (lf 12550627475)) (node (lf 833265998702641304) (lf 1022407285701640218) (lf 833265998702641304) (lf 833265998702641304)) (lf 141302345441489) (lf 3457327)) (node (node (lf 88255274378863047984037892) (lf 117660227125306) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 101161714303032) (lf 55531042054213) (lf 55531042054213)) (lf 109412288176133264657432618) (lf 3178857))) (node (node (node (lf 10403029131) (lf 117656804786262) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511117) (lf 8486466156383682871372) (lf 103915728511117) (lf 103915728511117)) (node (lf 114362766901390) (lf 6936804516513626652694) (lf 114362766901390) (lf 114362766901390)) (lf 16980549813)) (node (node (lf 1253523) (lf 7527091331768779194412) (lf 1253523) (lf 1253523)) (node (lf 31339638579237) (lf 1022408384273760268) (lf 31339638579237) (lf 31339638579237)) (node (lf 123159866687640) (lf 8560118009296671146032) (lf 123159866687640) (lf 123159866687640)) (lf 3547567)) (node (node (lf 12684845197) (lf 12080578612) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150619963546) (lf 1022420480244023328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1859779) (lf 3391803)) (node (node (lf 88858040197222780681601030) (lf 9298185936127558189114) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504451858438) (lf 1044959920737026108) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7584194605) (lf 3391859)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 119861129461846) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1044959922616074328) (lf 14564270279) (lf 14564270279)) (lf 1958119)) (node (node (lf 918828891648401546) (lf 981884784928833590) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015240155307) (lf 1008926169741606996) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698602707) (lf 7231916398394055458848) (lf 14698602707) (lf 14698602707)) (lf 13872496543863466164312)) (node (node (lf 1253401) (lf 1135001672419541036) (lf 1253401) (lf 1253401)) (node (lf 34638441930775) (lf 1022413881966198798) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510305357) (lf 8560172056890246201400) (lf 6510305357) (lf 6510305357)) (lf 3211543)) (node (node (lf 855771350710796430) (lf 837769594302578742) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216705591) (lf 1022413883576811558) (lf 69823216705591) (lf 69823216705591)) (lf 135805324288167) (lf 3244369))) (node (node (node (lf 1368199) (lf 688135) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 792710506539778060) (lf 1663115) (lf 1663115)) (lf 111830139851395718072385586)) (node (node (lf 3288473615) (lf 17046945918) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688749) (lf 1026938370838528086) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151126) (lf 972865486751203360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224653501)) (node (node (lf 14564139161) (lf 11677630510) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 1022413882503069718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1576329145255452762) (lf 8560262135479863541828) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3227941)) (node (node (lf 2617548835) (lf 8486466144289054965814) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196232862) (lf 96763667791920) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 128108541542568) (lf 3277151))) (node (node (node (lf 1253521) (lf 17046683655) (lf 1253521) (lf 1253521)) (node (lf 26941055082509) (lf 17046683760) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 792711606051405838) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2007157)) (node (node (lf 14027071633) (lf 1135030262003892320) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 1135032458745348196) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 8560118003799113007142) (lf 66526426882133) (lf 66526426882133)) (lf 1153061709118554302)) (node (node (lf 14698373275) (lf 9371954891426951331886) (lf 14698373275) (lf 14698373275)) (node (lf 101717040758936) (lf 1022420479841370138) (lf 101717040758936) (lf 101717040758936)) (lf 140752589619408) (lf 3424565)) (node (node (lf 125906229436579) (lf 126456320278586) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 140752723574840) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941675) (lf 3342697))) (node (node (node (lf 11476787339) (lf 1035951068658057312) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 8486484170782192386124) (lf 130304812884109) (lf 130304812884109)) (node (lf 130855441318030) (lf 1153024868766679062) (lf 130855441318030) (lf 130855441318030)) (lf 8523817079)) (node (node (lf 1237015) (lf 102266124582956) (lf 1237015) (lf 1237015)) (node (lf 11363716799950764785700) (lf 846753702403866636) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1794139) (lf 855780692532379696) (lf 1794139) (lf 1794139)) (lf 3260681)) (node (node (lf 1548429) (lf 8043699249423435006004) (lf 1548429) (lf 1548429)) (node (lf 33539064504365) (lf 1022431475360464928) (lf 33539064504365) (lf 33539064504365)) (lf 107598678076773038304280644) (lf 3350935)) (node (node (lf 96218610196643) (lf 123158993305676) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023044291) (lf 140750239850558) (lf 127008023044291) (lf 127008023044291)) (lf 8389501005) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 1294471) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 14362214486) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 140753059471464) (lf 15638012101) (lf 15638012101)) (lf 1958063)) (node (node (lf 1215997189231337478) (lf 981886983952089146) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 105015240155279) (lf 1135026961187029076) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 8560081971703559094304) (lf 14698569875) (lf 14698569875)) (lf 1040507)) (node (node (lf 3825475609) (lf 9298167914032467279916) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 1022424877082640398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389353549) (lf 1153025970828460092) (lf 8389353549) (lf 8389353549)) (lf 3162395)) (node (node (lf 158336117121048) (lf 119858981978166) (lf 158336117121048) (lf 158336117121048)) (node (lf 105015911309471) (lf 1022425978204897318) (lf 105015911309471) (lf 105015911309471)) (lf 9076870068535266394278) (lf 3178841))) (node (node (node (lf 204805) (lf 15033171973) (lf 204805) (lf 204805)) (node (lf 11745468587) (lf 139653010145376) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 882782499087351820) (lf 42336231399437) (lf 42336231399437)) (lf 2007251)) (node (node (lf 5435957261) (lf 1135019266887614540) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672337) (lf 8486511200076538052698) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 1153049058693939232) (lf 119311441649815) (lf 119311441649815)) (lf 1153060609606910140)) (node (node (lf 1270046982567772170) (lf 125356003328046) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 66524279136309) (lf 1022424877619511318) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338081) (lf 1153049061915164752) (lf 6510338081) (lf 6510338081)) (lf 3227943)) (node (node (lf 11476983971) (lf 9371954895824997842998) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 846777891659677752) (lf 5033730115) (lf 5033730115)) (lf 128108407095464) (lf 3391845))) (node (node (node (lf 1646745) (lf 981896878013235276) (lf 1646745) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 963882476215369804) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027415751) (lf 7231844335302459260950) (lf 14027415751) (lf 14027415751)) (lf 8121131061)) (node (node (lf 1237139) (lf 139648580960368) (lf 1237139) (lf 1237139)) (node (lf 12148170915) (lf 1144040757646000230) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865689) (lf 7969849215037097885734) (lf 66526426865689) (lf 66526426865689)) (lf 141304291885280)) (node (node (lf 120407194820747) (lf 112162266251316) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638710399003) (lf 1022431474957811738) (lf 34638710399003) (lf 34638710399003)) (lf 1153045214162190496) (lf 3522871)) (node (node (lf 810742502202319010) (lf 139650460008506) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1026932878649893058) (lf 891816086956720188) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1859787) (lf 3285391))) (node (node (node (lf 7453250302387237781643) (lf 125353386246244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 8412724216084984234060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901350691461164236816) (lf 7674566195271317061658) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8523800679)) (node (node (lf 10256777044238889312262) (lf 117659287601196) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12148170917) (lf 1022425976460066828) (lf 12148170917) (lf 12148170917)) (node (lf 6107521051) (lf 1153029268558086192) (lf 6107521051) (lf 6107521051)) (lf 3195149)) (node (node (lf 105014166282395) (lf 1026919677798547508) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685107381) (lf 1044959918857977888) (lf 12685107381) (lf 12685107381)) (lf 134705812644005) (lf 3227973)) (node (node (lf 127005875298467) (lf 13691191372) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 124807723860036) (lf 4899528773) (lf 4899528773)) (lf 15906676909) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p26375 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2e2b783ca8b4b15b42d24113806a044a08ac035022902be01980ae822300d408845858ad616122c4c56b0b11168e2b685a28b4315b42d0459f8ada167a2cec56d0b390dae355836a86db1aac1b6436f8d560dba1b8c6ab06e1356e34e8d5a8b0f15ac2c3458b8ad6162a360c6a50d811afe35286be8d771a9435d46b98d4a1ae2736c69d1cd938063548e009ba300dc6e84c2d84b2095461646e58dca004a03bc0af00ee01e42f24e7b9a26343434a8cf09cf329544a382b7121939de1fd856f078e195273ac5e1049e093432a8e738932126c0104e718bc2177c03f8dc49cdf183c2c94e6d8d421a8c4f44e6b8bea072c12e4e6985c60e7c2674e678072132255cc67f0d022ae2732c6130c1e2562731c437015201fa730c035006e0cea72fcd4f0f7939762b286110d0e397272dc23d0732396a72ec1ed0b25396e309876d8d3a1db26d2c6610be21ac634e86b08e931fa43a44d57847a355a3b6c6b11b4a1db272cc5330d8912e625c86549caf1a8c11e839506c10bce17987c38f861fa43ac47478f821ffc3a34e558e9e1dca3f8c7ff091e1fc271ec40d1c7935de6bb86368e9b20543a64e53841e2e9a71ece3d009939460268e3d0115393e3f487c28e1300ac40187090135393635386ab053e0eda725c60f0b211bd63fb86f500991cc63cd819d0eee1cc2724c8890732226a723c12900c5391614c82049c8712fc0ca4e418f3e1c5640187149c4704cc71147ef90161fbc31b4e3f9c7e23dc1bc88e69c7f0dec1be895c9c5b0674716871889cb10242724e3d9c4e1bca560c72b03492a7e28c8a9e952f147c28c886094e72a5c2938a72953f147c28e8a629503289c28e8a0894fb29f454f8a810a362a8a54fc5150a2e29b253ecac114fa148454f46ff825604420a2c1450dfd38ee52e8399128d1d763ff875c9c7319a471bc7ff0fe31fc431b47a38fee1e8a71ac7271c67200c3844e31833a38be3d18e2d8fee1caa715c7cb0ee538a63ca8e27900a1bfa712c1351c4703540314e2181ae018a2cac04d0b2a1e9270fc03305651cde3fb87369c3b03340314e1b826e018a70cc2170399385e354861b086a1b64322850a9c2b380428885e5093e12741228e1384820082708c14b1aa30e0c6a84e0f85d60ba46e64ddd8d460e5c6ee4e0d81aa06d23cec7ff0f3936b606c80628eeb1de43ba47cb8fd21f2a409c6a3072e36b23b6c8130eda1b1e34f86c70c620d82705cd71100d382631382b50555381e06c848d1c0b01841684e038cfe183c3624e018bbe193c2884dff84620d626fec42b08a537ee20f80629bf31aac6f983711a9a0ba41758dce9ad31aac35e86bf0c8235a238fc8030e3d37de3968df58b2a01326f9c6ab0bc609341278d4a9be31cac3b2c7f70ec91da63dc87689bdf182c36247dd8fba173a404c68b0da11bb637688089bdb09242f24deb8d5609241d2861d0db2191c1b94de9815a11ca6f3c14b09dd37963558249074a18741b586470db137863028de09bc7090c1c18de1812a09fa6efc3f91a9135963558d649bbb1a0c36444ef8d560b8c1cf836c89d713ac02f84ee859b1aac1d386d885970b3402c82ca899f1a4c087833a8993133c32284c89bb7184c34f868307361b1a6ecc437086600826ebc69f0cfe183c3634dd58ada185c1fc868f0b4936fe2158dbe8da70eac3694dd38452088c2c24dd18ada15c41024dcf887610e40104dcd886210b40104d6d9ada1eaa6e5c3850c0609ea6e4c5a90b25371e3e488189b8b15bc2b880209b87180435f4dc19a9e1f826d9c5ef1b66189c3a688150fc136fe3028d929b7b182c6ddc69f0d8d36e62b5866d0bf616126dbc693021e0cda6dacda510251d4632984d08ddf1bbc3a847c98ffe1f226d9c239056e0a421a9c3530b9d36c606882ce9b5f02541404dad85b20d826d5c23d05b20d9a362c69f0d8936a623c86249b4f04dc1ac47a98f52369640a88068e9f1fa43a746f781be03d22cac7df0ded0a7601b8595053a08126d1c2230372078a0a2c8050e51050e0a280090285368605d819a81c7039407186549b3f0b741b54d9d82221a4c0894d9b85b60cda6a4c6911a9136666cc8c930442327a6ccc21d043e328a6cbc12f00c5166e2b6859b0bc936560dc81e09b271aac12185e49b23185c6c7c42b0bc9363601b822700c5362e10e83469b1300e420c80629b0f32fc3118cb49b0b15b435386890ca91cd640287349b03088c6c04d83826606d26c0c0370372081a3c3c8030f0d35fe24480629afb06ac2ad4d7b8d4a17ec33686ba9af3108c0314d778fe21ffc3b84d5d8d5235726bac05709d935ce24884d50969057e30f847682b7056c0af80209ae320543b64d6f8d3e0b6434183671ab21b1a6b6c6ed102d35ae08781969aab158c33485f51aa935a62eb836a9acf043c26545838ad6160a6b2c36d06de19042eb86c09ac71c643fb870c9ac31aa421785109abf1aa424b8d5d886a142a289c6a90a25356e33285f906fa1ac26acc8170edf202c3b74d5785ae0d826aac1cb0af5354e20f85bc9aa3090c1b747938e12200c3c94513886a125c28947d98d3e184c11c86c70b9e205c1a9c80b0fb10d461a9805d06a117de32c85f70d61353e40a88129a9b144432983709a97144424e849f004135262b68619040216926a3c68d0db116de02b805d05a116d62da80610b6d) (q (ReplayFast.packedGroup 6 0x1d46349810f0ea2133a7b3c6910c3208042cf4f658baa178c13d4f638c063d8633786c09ebf112c22885e49ebb10ac22c4f37818e3cda7adc58107c13d660de81e29eaf15fc0f147058e721c127aac70f0f6d3d4e27d87229ea300240424f4f83a23d360f9873b0e653d2e18c81b703e53d1e0338f468e17389c3854f4980ce02727a3c09b1e8e1c2a391c0dd028203ec38c87229e8f389c0424f4580d2020c7a1c1410e3e1bf27a0c6510c860ce2363c6a30c5e1f6c3b9881b0d8d18be31786351e7f36ec79ecd5906c13c466ec8f109e7716041f24f399c7e25c4486837713b93cde0368096957f10ac7584aa1949e2afc550851915352afe291851d157d3cd63e086989307199c334865b13053cce37c87f89e63037407c4f2f816e02d464c4f2d825e0c041ac4f2b80d6026a625c0c30172312a794c71901f13c9e309823d0ed93c966038ba30b1e305a726c0cb053e393403b4f238bf2198c35849858cba197c4c247778eee1c72790ce7309953c7e33f8dd71b8e1fb278ec653099535362098d4c9e371f0440c41cd836e073278cc26b03c13c5e14f80cb05913c5632083709e0b0b8c7824f138c2e07fc2d24f118c2e1792787c6130d953c363ab82f49e1719bc1c082dd0d763c262eb83709dcf09247734ee9843637d22f9c5f31dd13c1e02b82ce9e0b0e7412483729e0719dc3644f0184020cea77fc0e702253bf6121838306d53bee30b868f07f2167277cc4250b7d3bde0e586690af13bd616a8e369de7158c71b4ef186f21fca369c68d0c3a1b4a777c6791c6d3bb611f85e4811702ec0454eeb8c3a0e9436c4ee987a215ea773c37f1b3d3b5e1bf8ed69ceb0b7473a8d9e9d0719c47414ee59cea0dc2771c4811dc310ac75bc6171d6d3b7e03680209dbb135c25b4edb824a044276cc1dd0b093b5e16e836c849f093c1b74ed58b4e167a6fbcdf703353b4e030805d09e93b462f1827e9d9f169c2c24ecd826a13d402d81b49d9704cc1ab4ec980ae1232746c3831d193b1e2aa854f196d3b1609381109d3f124474f4ec383ba17fc2c54df982ae37e2760c42f1d613afe3018ebd871e1b0275dc7c10ee135961c38d649d7310bc2854eb787f211b275ac3c507b93ace34486150da13ac6302809508b13abe3358e369d5b169c1f3859c9d4f16742d185d10c32374c75382029d57169c754c4d30d2d36d66da86b09d4f06e42c24ea58c2a1a2420b84250b393a8e11482029d430f4c3c2804c9d3f135c25a4e9d8bf619b435c4e9b8d2e3a663e287f89d2f1fbc40b4e95867a0c2a73ec5fb1cf93a4e03a80ae9d2304dc27a4e8f8cb616ac34c4e8d84860dc2745c37f06e13a26118834e9d0f0abc1588247040d1d56124836a85871bcc3aa82c29b5716ac2f98daa9d0b12042ae4e8383ba0c2a740c77d07a539fe373870a9cfb19b42c14e6f870e1af2728c5d50d71392e240842b08d9391630e88089c47186c4044e198c021ae270ac65d09b61a5a6d9c4c9098e126c0884daf892e142a6d5c3d10aed35be26c86969acf186c3684d578f3a12d2237c5db08dd35361e083fa9a97135c34b481580463942405c6a91c2901de0198076900b0adc6d948038d52352a3ffc6ab1a991ff61cb8d6e8fef159473747f58d26359a369c6a70da51fce3518d568fdb159472547e9806e39123f3c2311c451f7e0128e188fbb18146d747d3872a36aa1b1c6a306c515de2b185768b2315942c841cf804a073a0e8c02503a1073601281cc87ab009c1ea43d3804e0f4a1ebc02707ad021e01180868113008c04440838046020a042c0230109022e011808a81fb00b407e40fb805a03ea080c02d020103fe01680fe81f300b407c409d8056027204dc02b0135027e015809e83e300bc0f841f3805e07ca0f7c02f03dd07d601781f487d700c41f543ed80620fb21f4c03107d10fbe01883ee8d931a7c36445938aca164a3dfc80b0f7d1be640a86f88f8b20543e2475b902a1d6a009c7df00251e063ef87808e831f7c3a047038fbe1c0a3e8c7df0fa51c3e3ef870e8f331f7c3cc478d8fbe1e323c5c7f70fa11dfe3fb877e8e7f1fdc39f47198fee1c623bcc7f70f151d7e3bc875e8e971de43a547db8fd21f723ebc7e90fcd1f063ff87fc8eaf1ffc3ab47bb8ffe1f023bbc7770f751e163bb87848fab1ddc3eb47a78eee1e9a3cdc7770f351e463bb87908f731ee43ea47558f721d523a1c7b90e851ce63dc87388dcf201437347ad900a1eb23bec8050ef91c8640287208dcb200c37247b390061eca39dc8030e7518de3fa86368df71fcc31b46f98fda18da2e7c7db0b9d013637d804c8de71be402646f18de60132374c6f10099004e37480128dd71bac00946e78dce004a6e4c6090aca37223d5c81710161eac28443618d460d821b3c6a306cd0d9635183648bef1a742fb46cb8d3e1b2a284c6a10a1115e62b185788af7158c2bd46ff806a1bfa6f1c6051bc535463558d509c231aac70848098d4e20226cec0351b390a76112829c9ba715ac6e94dcb8486372a6e1c6a51b85367e3558d9e9b2b088c6ca4203806e080a102c0370409081e01b8206841700dc10543fb80720fea36ac6a70da91b5e35386d68da31a9c36846d98d4e1b626a3c6a71a8d082601b82088a1f1aa4287450d8d5214321b9c6ab06e5142e354850a8a231aa428846bd8d4a1af20e2c5710389) (ReplayFast.packedGroup 6 0x434627d8534a19f009c2038df48e1306743848726a19b0054098842100c540868108084a197105c0314f47888a3d1a864c7910099431e21e808485071cb40ce427984f2175c14140fd81fa11d41f650c58d2216ea861c71b0f1a0fa2860c5810b751e063c084e0a17f166410350bd826e0d5a85dc3bd07d142e620f83e0a16f10641fd50b5883a13c2859c137084a13c280fd01f033542c600a841b1c4142be00e83bb022612ac1f450ad8782104c1ee50ab883a13b27aac0b90a7a13ec04d8f550a6d42a638f8140a14f02fc2218084a14b01a404250a38d163d8a843c7970f2a1de47139087214310041f4509f823238b407d509d846a018a84dc0b3088e3d1a84cc0b31e8d425e2ea84769dff05ec77f509580ce02cc04d5071830e41c2849c3bd09660fa2848c0df031a044a847c22f1b11423634686d4a117186c36b5089884215442795087801a02127b5c0311ed54216200847ca107111c042508180ae016c27a507f87860f7a17cc2f903c50c1e07a82fb060e1952039c6170b3d01c603880730bc941f62c083de9eb7107c7ad507b851e02727f4c2231fd141e6395819aa0ef0164030809700320f7283ac3bd0b1e0faa839c18b1d2509c613882caa0e304ac77f506f88c2119c2f2506d8842153c246503f8e46050402087250e0602127b1c61b0db12a7e30f903e94fb0eb41d7820294e71964358438b87163d8a530ca9f14fa29cc291852514c12a7e54f8a7c88d711a423585e48e0b12c407d408981121c140e6408784ae021a822c213208938be0ce8e2f09c115fe2bf8da2a0d700bc3798769068d41a63a181f2a0cf007c0f14ee9804a047401684111dd1419608c80dd1c5a03e2831c0e70dfd35d602d8d74840b0814830c017015d417e10781b703a141760608fc89af303646bc505b804e10246fa505980d6027282bc66f0cda078a82ac4b11691414e51a85a9146d414603a8dc4a09f22dc44d8397112941361cb89a0a09702d459150498c462dda75ec6030c7a3af2552c5ad1549411e3218651030a060419d5045862a0d1a81cc5ad148140b621084f4951b15b481c902d07a22a342d48a88a07316bc2d58a8707a22aaa81bd0371802101c6084e53a072394c5ca5043864e081a820c0c7207f01b4057503d80d2020a81dc12f06ad40e610d8215170940de207840b17f540d605d80c3160140ce0659031853e0b3a817c30515a1157e2af8626972f2e5c5dd8211174d2e5e10f8215172d0d6602f806106b124562f48914a05b15ac2b68ab1155b2aa42d48aaca05729ac53385ab14c940a608e84af204f03ec72084e0a04b16a45265023810640860a2819ca03f3e343934ad18ad615c48074acf959e2b342d78ad0959f16ac2d68acea03b15d45b8501b823203ea80cc6430c9e132a5ebcc1f18361a545eb50178a96152460650158ad615c411781e2a0270c6459850118a2228ba5e2c41b01a6113c24645b98ad615b402a80530b712e1e5c385751789403e11681e2982b302460a84b1168d4036070900b80de3712804c38f200f19b4360500582aa054401050038c36351a800c60b0cee36ea48fc671123d16562ca84e09fff1bcc3b48d8a9ffb17442eb82ae9ff7368c7f48ff98bfe160a7fbc12b097e04527fac3c107c11e063c087a49fd7037c7f54ff3825612fc7f8c41709e13fbe21a84729fdb130c26286549fd7049408a46f7824a1bda7f4c1b903bd3f9e11282330b450936174824d06d53a8e2d28ea30b393f962c5822f0b053f8e2fe83d90b153f8630282809f3f196c7cf4fdf81923a4a7eec42f0a1d3f6e1d08d469fb31a0c6dd41e7845a079a7ebc01b03c53f5638787249fa736d43624fd1824e044a7e7c61b05993f361fc8efb1f9613442d286ff0452006c1014fcb87f21a3c2634e598d0239627e4c6f515813f1e2d786969f8b1dd440e8dba9f3b3e742bc4fc3821e13227e0cf9d0d2d3efe34b8e990b213ef66dd85c906c13eee34c855f8f821f920d6c1ad09d2157a7dcc1cb0df6393c2bc4fb78fb61bea7dacf1b1b753ece75a83dd0782131a7d8c3e519fd3ebe16a86f89f5b0b6c32a4fab8c1617b423d86249f5308ec1b04fa78372080a48ac60b0cee16bc48a8dba9bfb12046fe4e959036206472787c10af21a640e38e949f4b191c1854e759cea206a7d1c7bf0fc53cd679a88189f4316bc2bc8f9d0d313e7e2d785769f3b1efc3fd4f9b826a3e6606b81b48fd71d2c3f54ed9850609fc0ea8245004139d63eb86269b8319941bc86b09ac3125c6b0491f8bfe3b6248ec6ab1ce924566e086248ebf39740f687cd0ebe0c82489c915123a244c28c8916923b1454291891c922b245448c851d123d3e5e24680cd08ed07be14781ee9b2336441fd4f95822a03a607580e90ca93dce215861f1ee53e4e1f487138f221c4a7c8cf8d0dd1117622e85d508a91cc6061873108f93e3e2c781f0800b00140424d8f87c20f742fe8d8e9f1b1c5407c4f8b804602fc374457d8afa11341ef4f898bae178c22c4f87884612327c2c30501e93e0e338858a88eb1e4438e446f88de11d27c0c6150db13dfe02e84f29efb03642464f0780ba3c1a7bdc0f9001e07ba7bcc14d0a193dde30e83af0dad3dd62e885db08b13dce3028eec9e8b13ec7a24f71823620527b7c13509e53db63118d448e1301ac3844f6b880a1bd27b4c061059d))) (q (ReplayFast.packedGroup 6 0x458e2b19162a3773ccc8bc51b9821e06428adc01f07b2456a173c2e70041352e32e8d4aa36f187c21a9147048e44f22d1c6910b4545e632e9178a35319748d451b58c3e10d42f251b387a23e7a8d8c201066946be3008f609a9719ec6a551ad80be01742df4631879a11e422942f38bde072c2d78fa10af218c417951ab9f4618928aac14d1fb93b562cf91550b491a163428e368abf17a42d7855f22651d3e3a787d70522189c0f48ed49fe73fcc237448b83d20cf419a40f3812a03cc24551a98aca19e48b051a78c36465a786c65d1e193f8620e83dc891717747ba8fe103b2122a8d1c5d50bc60a028cbc42b232d115622e841308a90eae30e83ab1a8d024e22a8093011e02ba7c1cf83234616128d2c3c523453b7633d8edc891312241f04ec39d86247c8d1c41f07b946862408f5ca33f0e8c7734ef58cfa3bd28cec0e721cd45a60f69168a337016402b8356a33316b43135197890211ca570c24906dd2b6e286850f0ca6178c1b84ad795c22b5c2d58ada95bb16bc56e519586e617742f186d9232719142884fa18bd23e828c8c5e90b5e3e7c7d18626a31f1be43de518d885637a28c5c5d10bb6114a1e1c3c307c546261188356a30f18046fe50f3a1e60dc28c2c60d0c4d460e0eb830aa303075c01050f1873a43c28bfc3c307b945f61d18d9ea2f716142c48413078217f41ee51798cf6135c34d5177826203d21fbc03907ee00828bac06109e1457e2ed85108557365415582b30456457a8b9cfa31ded45c63e287e09e031a44780513da27a142a8b7d0ad0b063f9620c8fe485a3036416843c98792128237fc6ff09a13f967f285bd0b0545b60a5836ea2d7052c1b651698cf218242d685931d321a628b3c445210d45965e591638ff6458635084930fdd354e6e985851aa6162a8afc0cb05a145660a59158a2bb02b40c9515b8b163f940ef4f0582963c128acc2e3073e0dca6f4c61f1bd1455e12483a306e5455620c85be9f4b18e47d251539c9e1f5c2bc82550c4d45460948112a29f08043488f67066a169c19e86989b3f09246cf40a3814611ba8a6c0df0225452e04a81ab02f1452612381fb038919862f886610af1451e24e90050a1a143c24f843b0041127624e91458872142a8a1c42f012a4506302845aa07740ec185513f803e0f1c709513d8c9e17926bfc2dd1d19122e2458d7e857717a42d78e4f0fae3e7c2208624857339d480082b90576206c89e874f005e00ac14a513da002206c7278f9f10321f0473a85af0cee44e434b812320b61d9c6c5513b848609ea89cc5af1e6b3cd48004e758c1617a480085af1ce944de11c8e6aa26b16ac72e4e098c323d9c10085a71c112afe2408abea26719a42d7912ea263125c75c4fbb9f76189a408cf1b20011d2e3a588109b6b36d46dd4ef19b82382c7784fa985ae0ddc7d44aa58b5e2a92897c33f0cfa1a62788c56d1e213b963558ee482ab17ac0aa478188121e02843c0bf210d437e20990de8113083c0444307825e0c1a73bc0391ced3f163418fc48b8b0e242e2509f81ba427a7aac06b1ea943ae33b90ea9e8f02e47a3512d823206723afc6870ebd18be2e3862e900b183440250fd85b243f2709c6151c253f663058fd8a22b100c88a4e21806a388287bc38f21ed44ae05c8f2a810f02f404351298172026a83ac40b20e91c1608e87049f1f08547c74e8f8cf23a3a804c5fd201109ae068826aa23704ac88d50c1845e4302884c22f221115f6211857c9ec30e347b050f5870243d27abc22f1ead422609a908885f308b417c5091824a424283ec41f20f942fe11490be9dd71a2c77541cd841e07327cfc5e91f3d449e2fd90089f0b04bc7c24f138d223c4a892c0b31e913c661158f189e5f02e47974c4b818a312a3fbc67f0fed1fb633f87ec8fd308943f447d38d461f4a54fc0c7153d3e9e1118fa69feb104c7fa5003875a400a7c0c6891f013b0e3388ec2a247187c05682b29f8b0e5c7e28812a1fb08ec1cb83609c271a2475142e185c243f2405cdcd1c1e053c1b841559b6a3f620a8c0950ad610bc405845b0bca05440aa83d91c2544861c786be9fc706a40d380628b8b19c40ee87dd1fc6091412080f1004117062e085c51e7d447e34885a4a23b109427a4e1b8462386a135c22b04d60b4288dc4c1022943ee2a390faa233108427851178c021b02860c41f2181445625683e8a22700b408e86f4a223018402d82d0a21f08542ba910d836e073a885c5d508e53cee20f8f3aa21316040f14007804e1dfc37a800707a51e4e3c9847ca20f17742f18476828b05146d051058aa213d2397c7390e5d440e11785bea20304c427a4d79846635e203ec07d00f6179287fc0d7091943f616f80209c43049c71050fb880e12a422087818f020f4a6c9c2df05c237620a9ce8d1b26054c0a78dc4958302d456042b19c661c5404d800901f10aa615885dd055143e61cf8ed6a00f17ec80350f79dfa180c32086c0a1eb367c33790f38bae1b0222ac45508b217f47fa50f185c61d52877c56f0ad60f82876c5eb1b8143ae32c8fd2a1d305fc2875093880e424a843d0872109439e0948325022143963d284e2a1c711bc6a690ad0856185c23950e187ba42b41e1846ca1bf0f046c750dd80e60fea86dc44521af019c86b50d988ca134286bc0b30109099613285e4a1ab0ef485050d38a7a) (q (ReplayFast.packedGroup 6 0x158c2d791ff24b1464e8c988aaa523142c916c6450da1464e3718a3d076a48ec0a69192a1d33c343b843b593a624747dc8a3f076a0ecc874922d06ea49d41c68966a45b43a451f86e11af628d42b182d90cfa24741c9865d245a289c8b08817200228e2874ca3f05b219f448e83930cba28f47e08903047e43a451a856b0bfe147451391b58d5246d2947c5c11b6943a616c83931f82240c2f890e906ea36946da8813900e17246b88812a1d31474513814d0a4e27dc21790e8a51b16b40f688049ddb187c7765277a4ee1ae2945c2d906cd487e32e921ea4ff005493f52898f7a36aa943c727033d464e21a91931acd078e07a805d03c54a1632e83d117ed05563058154a2a716bc8a9528386f249d2940c2d91f813c3619f8f0ca4ff014407a527d8462365a1e5c3f3079549ee1cd9226a3770cfc5e5cbcb23753a9e2c190ad1d4d46ce8c791b2a48f491c8005279885e445c93bc63f0a1549d619f839705b219dc7868636a4e71294800527184763f12050c05901423a1a24bc49724ea144a0d0c67d09ae45e418b84b6833f067c02081a0a47f159491f526f861e1a6291fc5ad23fd39762d68e2b8fa638ac72e516d825204526eec49322c238dc40b87711bba13ec1b35165894e2fda7e0c23b06f63c8c705836097ef16bc7e08f9e923b48fc5fb891d1ad30e1c56d491d923a2fdc91f83871ad12866124838722d9247651386e117ee48fc48e8a19070e49ba50cca1909ae13ac7dc89a10cfa197416982dd12ce0d4419f916522f149be1b6814b1155247651c8bf7247e3ee44d088430cba1a2c48e8967067e22ac7c091f9146e45a449e4bf7a47e3ee44d0867d0cba274c35182d924de28fc1cb9273147240042528bf7103228d43e092711c6d36ae32e8daaa4eb1a3c1fc8fcb20c61342938c5fb24e149ce93786e0a4e348fc7dc89a10cfa19747b08967067e128c34d526f93a63ee44d08f81146e159416c86a3147216b48ff90a3143108261148208a4db07b42c9526b8b5a1642934c6771bdd35b66b68e58923b19bc1c0891ca4cf182c72c5265872640028ffc65d092247fa931cd59200149862b685b5183d49361cc90008f87072c77b87c305ed3cfe1cc8613047a3cfa7dcd23f1f72493292ec5af0bd219dc32e925ca4bf0adc73a525d903620642528e4f0f82496e2bc82ef0d3149364e98de711553ef63cc87669f733ef49268a39247e1b0c32e924b0dc23a7451a922d071a0e3c4b3890305ae3ee42489258a45b1b0c370922d0d7e18fc2ea850aa4b3357c50c44a58b5e158c33b869f0cba206c40c8e4f0f82129471b5257815a187c92acde90bc60aba7deca270926493433b86c30d3e48fc32e8a3924961b8492a896705ae3ef41c789031f723a7451a4fb98cee1a7c2b185af1f713ef632e8d7b146a158c2d787ef0df61fec7278fbca4ab46bc929c51b13ed494634f85650c1e3eda8b9c60d0b5e45cc313524f9ae21ef2926ca3f200622aa925c5ef0bda17a448189f7201228d235dc66f071a1aea924c9f7235e259a923c8170ede3ea291fd23f1479491605681949aaf355c40c52439086474a920c5dd04fd43a604a90e902f148fe91d91e511550d1632e84df068a1a6a91ec5ab0fed3aae77d8eab1f9548ee28e8a269d5b1b8c6b344b58cf6135c248879d0f8212d47568d4a9e470dec79152398dc6388a91bc1571d190b9e17282e6a46b053428947778eee14d256dc15715b548ce0ab83712463178c288514d824a4532751c3f90d1e185c751522f86e6191c36c522d8dc21af2915c169032935ae1d48d6aa45302b4154462f8d3e18ba6f3c3871bcd18d6351876f0c69489e3098dbaa44b0ea48a7522382ae3f72910c60b0bd636d290fc5af1f7b3e7c25486968c6f1dc47de462f8c5e18dc71b87751f7b20647de521d9bae46a440b462f8b9a18ba14ac0990529486e2d58e8f1d321fda90cd161102d43e60a590f88593089416452178d4e18746f6521582ae3b5a909c68b0da93da602d8f68a41f180490752118cde3862907c3870d7d48360ab8df2a32b0e9c0b091948c6b18d43f7520b8d160b323aac2dd06fe1d52904c23f1bc1366e07b8d9a82a70e2416e824302a61f740ea880aa40f0eb46a34d9b867a366a902c38721e1480e8d1845a8eab0e943aa4faf8cfa3eba900c6150b3947fe33d8f331a953bb63018ebd1dd947f620e83e4a3f711e423751bda37a03ea8fcc68b23e5460633685fb0b153e0e8c08f82a3ef0e9c8f551f5874e38428f9c61d075e1b62748c3591d213b762488edca3e3169c6a551ef901a1f048bc51ed8d2e12a42bb4eef8aca3bba1dcc14b077147ae0a58ed689131164244845aa3d3177c32a51e789021562704c3a91c1147960a691bea3c70b8432a51e1823e40828efc4910d0918d62e6863506c1477623c85589d170b7474551db8c3e11ca8c6c48123190dbe1d1836e8e831d0439644a58d2e12947cf51d9806e00e42d251998c1246628ebc5ad1a951cbe39781d0a37304e48dc4e299c5211f28eac3831bf1164e30485ad0cf2164a8e9c37f1bf147462ff8586a39f07f40a683b09e1b0b5478651cd9c6a06728e5c1190e61408603480bb204147263cb877f07a9471e2d686790d3147160d591b8a3870e4c7c046858aca1a128e0c7430dd545261729148a37f10d42874f0187523c028dec0130e35) (ReplayFast.packedGroup 6 0x1b6c7228e9d0da21b542e8839307621afc35d8d7d06ea134c31a87fb0cfa1a6c19f896d1dda25a23f8c65d0ac616bc2f491610fc61fec785432182a228cc19087f091230b6472b47f182a21fc209dc5690ace04f409d84fb0dca4a1c5bd47f18a3a29723d8c15114b90c861908151146614541da46af8dc23a722bdc5631e663bb2190c3210d5e0e541c981511466054416c857b071e0e344b9890f116e252411d8f0d03561dc41b2813922b915ee249865d02a219f416c90070af61fec8b0856314911abe32e867d05b20c8435787b1092618d43fd857a8d5f05441c7838d12e643a4487457b8cba054433e82d90d46401c2e0833f0af50c861ba83210d5e1ec60a88a328d5f0dd4803865d02a219f416c86a30926170419f83770af6458c49045c192e6401c8d78a4914ae464c501457b8d320e2e52485af14ad0c86803865d02a219f416c86a307162924519897314ae158c2498fb685eb05340c741518642197417a8151072e19f46dd85c70b92400416c86a31bba28b21d9c68f1de50bd60a883970cfa36ec2e483210cba0bd2190c151072e400450742f5a37e10d409c87f082a30c8432e865b02a20bd48038a0a864315ec1d9832102a2205c3b782f5072e19f416c91af200e3d842ea85c104760d9c09c850f0d5e158c939916114591abe4fc851b145117064849273120915ee0a8832105ea401c47e8a0b1f8e283a1d9c32102a2205c3b782f5072e0b641d990070af649cc4848fa912d915ee4828fa912d10ece47e8fa912c10c860a8838b02a2180c17a83210cae1b02190c57b09ee0c341a888190f821d7440b83970d8619f416c86a306b617041908e51243a458419f912f0ac62f0418f91790b4e286c52083b303d225ea190c7c1064117060a882f5200d15ee0a882f5072e0b642e08a07200e15ec51445c182a2180c17a86c1068318fc6ae432192c2282c8998a0e82a32a8c921815111fa1474293890111f64554443415195460b6433e839710321d7419081510b820d0428e8835141614649258a0e868317041cb82d9068228a4503857ba4e628b21a0c5c10f62170432c881b1c9e206417a867d05b21a8c1a089f913e2158c2f88e37094e12442bd89f3038e450a1a0c2d90cfa0e5c40c875d064214942938a0b0682283a2e0c65910321f0433e891f0b4e1a6419e85c10d5e147c28e88390b8a27c22e0c2f50b811abe503883d0a4e17144fa45c19d06194c8a28eb91d85054655185c106f2206c3eb82f51056258428e852712ca257c3548ec10c0a1ec423c81510d5e17743038de122620ad43148890a287144c6d7816b23452e061e083de9547460c551914305b219f41cb88190eba0c8440b876f0d86213c509865d22c222d42e685670ad206ac1b3813d02761b94393819f0dba2e028c1d1430a2a284a8a1ca312286460c40c498f8356263a8c1c7c105ea19f416c86a310a6288c509865d22f2124419e833f1c6e22d44b88563228e3de452382df0c7e460a551c3b51545450e6af8a30a04f182c31249119222148448b47b1885e3b048a1841b07c20f142854343823a409a190c02f005a0c821a0c659200220643e0881b1c9e182c33e8e75227224547cf8eed057603141a1834120b61ec4294524b872e400440c87c11036393c33e82d90d46158c32d8e75227224547cf8eed1c6e03141a18341081212542ca5249a476109c285524386f617027e3c65b072e400440b876f1036182c2f78fc6a4771a8c309823d0fb5477633786bca37b197c89750fd823a46f23fec6a3047617bc3ed47f1872e0b6435183670ffa142c3b885c70fe13f1e8a990fc9ddb196c7e34abb8d4a3bb24c7d235131d260630f91dc8c6f104437a42f585ea2aec1ba8a130b8319f432c85c085eb260417a865f0c6d26061ba823b1f8a182c17a865f15760e344c051dd815a0ab231bc38d071e239a17ac375072e0b6433e86370eae0bd41c68abb12c10bd619f82f4957747741ba865d157619f416c83970c5e124c518848f1ab947761c6865d06ea0e5c33e82d90c5e49d4249849112ca46ce6af89629de70fe42684e5192ca25a42498ef2957719f42e048138a1a143c31f8e508b830b641cb85c10d62204c947498f84da04c42ad497b8d1e18642cf435580b2015c1aa426d8ab644642ae426184c209b42f24891872e0b6434f867d0cba22444c78abb067e12448bc87fb0ff21fbc6a785c71b75224694188910a4e45544bd47538baa143a160c75305813ee60a480a703253e8e32e85af243e3e8c785c6970c4a134c8ee4a35811e10c422c43d98bfa373401083d908a524767dc89a1076b24741da91b324760ed41c39243144e124c51f869f247649241da867d123a19746bd8a351156158c1d1893d24f6206477a896702963c2a921d23b1ad20ed291dd253147a48ec1da891d0cfa490c93d893d074622aa921d24b06ea0ed440c92431e1a259a929ca3f123a46cc1da524b947a0ed4421851d1bf2289a924c3b5123a1b848d9c3a71155464e32e856323653ede7999132876b464c4e9891d07264a4c92c8a2723260ed448e88ab075e24f47db8a350cda445c9294fb7a32628e430689d3047a4964513849324960b64351867d0cba158c8b08fb70ff610a48999248a4b3464c51c891d13a60b64351839324b24a4e1ba838f071a240c4b390e9a1d23ea292cd007146a)))) (q (q (ReplayFast.packedGroup 6 0x2b662d685a915b13bde92e92689de719dc90f4ec38c3611b2760c41707f53a56211909c9caf10d42514def8a621a046f743ad875a42326b5c41b1f2d1d4612391b483f3043c349861f015a0ea46b581951cae1d440fd81f91d063c847e184cb00f60fc432982af0fce0cda741c13500c6105c210846e8ea30ea43a884cf22460fcc12582e69caf02b430f80d701aa4952728c6db1c3134666a58f1b1cb12f5638c873f1ef52f2e1c1836e978312f42374aa38296455a190ca150d76277c5518a5d0cfa0e1c42c83211466401c524865b0ac61a842498e4512e63ebc3de87f9243e295a190d20d06412dee0098725027d0dbe124814b06dd2a8e35d89df154628cc5a9c51d14292a8e0ab91be87733bf41dc8e8c951f36e47f4859e94f30e34803490d8ad649823ffc5fd22b517ce33385f28c6b17d477b42f98db618d20dec1bd05f10c861c3815706e2190419087fe90a33624031803308dd213e0178f909027196c74a4809804a41aa3d8c0590b7d1aee09d8151142918d631a86b924ee18e42ed86d08c6b17442ea9290894f1744404442f8a3a0ed62938a7887630534409431f8c064482179c68924010b7e217860124ed04ee1da831f09220bcc09d82df0cba19f416c86a3061a0d441d8895f0a4e25c21dac13b1d3a0c7c248813b05be197433e82d90d460c341a883b5076225a42b191ff0b562dea18fc31f05e6129c2e0c52713e5129e18f82df02760bcc4b1833f061a0d444f98a230a363a7450b8a1b07a212741f18d1885e70bcc248865d0cfa0b6435184a70b82129c28e83b502760b7c4b28eb90c8a359a253c2f3092204ec16f865d0cfa0b64351830d094e0cfc8bc87fb0fde0d445ea44a785e604ec16f867d05b21a8c26b89711d3a25a4253896c85e70c7c179851d0c6a285a179c13b05be0c7c32e8963067e288c6e18e9d06ea0e3c50d88ff05e6287a2e0c33f22f21fec37687ef0b8637021dac13b05be0c7c32e81510cfa0b64351830d06a228944b9849107630cfc8bc8bd51e6504ee09d82df063e197433e82d90d460c341a887b10762124426b85c1076a13ac29091bb12bd170618f813b0f620ec416f85c10a4e257c35d89fc8b831ec436d813b0b82280428d91e514610ec64f985210a4e0ec23d8c13b02a2280c28d8a3323ca22da1d8cbc1123904ee16f831f0cba19f416c86a3061a0d4409d83b509d6136c28a83b122aa1ec424891bb111d1ec618f813b09d60ed426d8515076218d68aa88a687630b7c1868351063e197433e82d90d46259450b833f09222f2a09dc635087a19f416c86a306b60c3409d84f722aa0ec418f88a68b831b6c45a413b85be0c7c09d851d12ca285c35d8a2c827718d436d831f0cba19f416c86a3178217045188491116a2afc09d46bb867e47bc876463585be0c7c32e81510cfa0b64351830d144a0d444b98491067e45e43fd876f0dda1fbc2b185cd0b8629246e08a5d179e401c1ba863506ca455427d8a328b831aec51142df85be0ed4291852109b619f416c86a30b8228041c6900713f2129c4fe45c185be0ed42918515235e28c48aa88b485bf0b7c293851d0b820c7c33e82d90d461ec441989f513e627f48a384d7247e129c00f89fb13f23b0c7c088fb07263f023d8c5c105be149c28e831f0cfa0b64351835b061a1ec48aa88a70763135c75c864f22aa22c440f923f094e451c4578aa30c2a0ec47c047b18a3a1a8c41e8a17145a135c91f84a7145628a42e28a8f12010b7e16f89210b820c7c51182d90d463acc35dca4f247e295216fc5c1063e197433e82d90d460d6c1868bc10db6135c4298a55247e129c5278a470ada185433886bb1462451c7c0849d002e006c16f81d707623e0c2ea85d70a1e473c0e243b18d4e10bc8aa85fd0bca091c1d846bb90a6124416c851b1402171445a813b921a08ec30a8a5510a2213c29c81ab1f020e4c1d789471cf20b2c30686bb02762d4c0c591968b8305442e085271ca2280c8aa88b68b83170449087b08b83054418f8a25092219f416c86a30dba0bb41c685c09ca30544722ca330a3a146c52e91af140537767d3917a841706fc1054bc18db6288a5bdceb312d52a8e51489f922aa22b2547d1c31f8124861c691dc8ebb1b6c74e475b8a46280236aca8f0b5e2a1231ac151116d17262e48624894702b40af43218baa1b0218fcd5f06420c7c291891d0a4e1b54345865d0cfa0b64351835b061a20f451689f50bd618d449d83950c1a3bc47e0896512020e2407985c50db228a41d88563094e06ac2518f331f4518d618f83210daa149c4fa8523123a1a2c16c861d0db20e4c7e08abf1201129e32e91650af50c7e19086d50d16197433e82d9145a28c425383b509b614844fa91af12ca0cfc34d87f90eb61d7449d839512420c7c51581e90c2a0fe42d244a786421b54516865d0cfa1b6c31a8e9d0946129c5fb8a2892f701ac39149218cfa16b49368e991c291fc6098911c8ebb47e445446eb8f721baa36ac51d0a2a2474249865d0c6a295445a851b140221444278515123a124c345865d0cfa0b6418681ab23f2251c1ca823d0c1a1fc452385fd0d7615942e1813b149e0d9c30a87730ee21f5c3ae87c11e16169c2cf81e91f4e0c7c2c2833f0ce225c235dc6a31c6e1bec3b8836706c204e427f83750ffa452c48646358d1619f416c835b061a) (q (ReplayFast.packedGroup 6 0x399452785ab1f7d0c6e79982bb02a60b04297891d03420544338866f05da195c26f89b1231a24b4309823d07320ae44e441a18cde068425a831b13d2467c4aa431b896a068415d81531e6619bc2978533123a12dc18d84df233e0efc4a544df8a360aea18dc1a1096a12dc0a985330cde0c6c8cf894e86370aec28d86711e6616ac32b84df063609241d1912303d21fda18dc4df0ce23ccc2d582bb0cee158c33786570d2e1fdc3fd87f903d245846a78e691bae0c6c49644df8c1e19c479985ab0576054c297891d0cee158c33786570c7e18e42698893098e0f9c2c887c70f921f2c8b08819100228048c6892d0cee49bc6eb44b79e660aec0a9852f123a19bc499918d0a36278225ac2bb0a3a27448cf81a112760c3e28e82ba860717c433b860b0b5e149c7cf86270c4a3bb480086610d320f3c10b80c509be0c3c23e8fbd068d06860d083030576147425a90f9133d12d679983030ce20aec6ed851d1de628b2181c1531e6619c433786410c7e0b042998a23060626ac1cf810f1b6e133c1d9833d03d2486c52743039e6619dc338866f1bb6206c40c87cb0f8244d41818a4e858319bc51841a18576068428e89d085773ccc33b86710ac618fc15d906b0be20b0425a84b71116184c1cc8dbb2492206a25bc2c11f06273225aceab0583281c45282c11e66054c33b86710cae18fc31c8533140a043c26583b31f6e134c50683e7091716ac74d87ec85833ccc25b899b05820d04799906b0ce217c415d81530cee158c320839b1bb6206c40c87cb0f8244d425a89e5091614cc18189e2896b1b0c50384f907721f6447e42c1926e0aee1428153057612d41868a070a660b0445246cb90023c2a25acf33096a12de0a8899a896b27348cf88a4891726d40a889d685773aac4524157a31a24da0a9c153096e25640ab8671096a17c479982ed0cae2534875848b0d960dec507893707320aea365c6770d8a206c2f890eb06ea20e450789cd01e6454c47e448b9e6612d40a984b702ae25644a686710be243ac1ba917d139a3ccc33b86c510321f040ab815302a2266c36583a9091628324a6d18d129925660ab84b50c7e282428c908c858324dc4cd883903f228120abcf330ce2055c160489fa31a24ea160c4b7096a147431f82c0911b22342a785511979223669e855319611b2e32b8641244912d63378f33142612d4511867109ae223225ac66f096e054c7998671113e26ac4ac8677231a3b8c25a8947149e39943658dc7226925663378f33142619c424b888c913f054c79986710cde18fc3fa84d3111b3a0452a44b78cde22345008a13068212da44ec1191c5a03fa44bce5f1b55224e26987f4911b0d04252c4a513e21b2628f8a068c0f280425bc51b146112d61cd8946894b147429389f4892f136c48e415382a63f321dfc94f1dc625620d0c66f13b9055e779926882a73ccc45286710cae054c2f886771cb5054e1df88a51e6619dc28e84a50ce218e40a9880d1032369436283750c0e22bc8ec8df882a7054c4528f330a3a129433884970a4e3bcc0ab83930736224c90a889682af0e4c0d08157113e3b9c4464157a262144c0ab889c83431f043ce89a7114e12440d0449782a6229479986770a3a18e43628607115e12d44548497114d054e25288a50c7e054c36484b71e6619c42f886770cae396e2d58e031036206472787c123d912de25b89d687e70fcc23646c982a6229479986770a3a19c42f886571cb61b2440d88191c9e1f048f685ab1455396e0a988a50a3a0e4c515848b9c06122c40c4153914a3ccc33b851d0ce212940a983930d923bcc516863f13b212de0ab92311d15054e4528f330cee1474252863f096e206436286131aba27440a9893a896f19044528f330cee147433885f1094a195c3e084b7229e396c7e986c506ea149c7798a2d1cea273c89889ca9ceb055c1b64df9913637e44544e5b8c2637c649c8d5f1275129679986770ce2195c3208151094a3f342f88da51cb643ac40688070c1e1f046a786c90726222444a914f115d122e3e087c91e6619c43208639247a122c7474915823e06946f88346894b19bc25288b4896f3ccc26b8491096d12964528f330ce20efc1ae88b1094a49a21dfc8a51e6619dc28e86710c7e1b242938ef313fa0b0675c8a2c857719dc364881b1c9e17c40a885631d0239d489c891505763e7c091821d018a103400383bf058142366ae8a06929b182c309894c9d0319dc9348f1b1dd90efe91d8347077e3a043b1506b8cde284a7e6c66f11693f1e1d983f91d6e3c4c0868dd8855f0ad41574fb78c7e18e426846ff8c7e18e437f84c691bb16a446e4fa38b6a35127cbc51b13fd3cce459866f14222964755851d145d3ab633786391d593aae31f8f788ce33ccc3388a0a873b148c48e43038cae18fc75540f38c0a03ca0a9c39d21e20c0c0a94f7b8832440a76ac6171f9907667d381d91da9054e3208639236103ce07981529e673ccc3388f7b0c7e3ae47c8c52713f13e0e320863f06fe48ca7bdc51d14511fde33c8e9b0fed366e09d89d6896f195c31c879d0f8212dc6cd869a9e6719c43378a469de7206c40c8e4f0f823bca790c5e90b5e189c8c887e509521f047764ab18c723d8a556ca2f0b5e28a2555c51d14592a9e5538ab10b562aaa552caa515593c365078a0b0b5e28423d4c7a90a11) (ReplayFast.packedGroup 6 0xd4738414982923712716c0b501822c5a70fc5ab0b52294a70ec0df166d37e6019803705652ce618e8b389be715b42b88225040d05760ae80371be5371e6e38b6a9be717642f083a31c3e0576328815c9bd315c42b7807501c200826eece331b931c9c0cd4b35966a2d242c78b409b8f404c5b34da59802295a60fcbef16e5205612b881497df2d9c2c78b7e971f2fe42ba8b8e8447088c190415d82ba455a168c23105a12eee3e28b7e82bb05640ae8dc486430c8452d4b9d830a360a5cac635249e3ea22ddc2330b752e162b585711b492b4657e844517f509565b4825516dd24565758b6904ae2d9242bc4250b7521561128dd0901315b42b784bf07f51fa65c2857517390cde32186510ada15c419b87e91e811f1680e8b648c5b05c40b28e708aef009410c8fc889bb177c2e9862c879f15c42b78dc68717174c31e86b88447088c19e8a570ad615b42b88c1f079e0d342da838b14b63af40f08b951d7a243c2b68a510cf215ac524865b0c1217a460f8fbb04aa0e345f743cf94ae088c1e78ebd07150f3e4b98ad1183e15ac524856d121e072c2da8b94861315ac2b685b4844715ac2b685b5044509fe0c181b48447295c1848a5704460f3c186856d04fe215c42a8bd3172a305c48a8bbb142a048c10c88550bd2199c2548a51121e296c2bb8679057e072c26e87bd10121f146e44915856a15b452b885714a2296c30486791e42285213fc6e10a720f3c1118a57061a17642ef85530a9e245413f8472922b15b46cd885710aa2f4c5ca8c1117760874061890f039624526e3d0051c0136ae20e90ee983f15ac2b68855149130064a482b7121d2b7e2968a3290af15ac524427f84fe0b2a42ac5af0b522b7a111c5710ad6088c0f283cf9d7a295c1c5c6dd061315ac2b68a4914a216a448642238ad615c4111822b03c23af436e838a84ff190c328829f05360cd2111c30905da295c18685e10ad6174c2b8856f01e2088c0f0827f1bc205c404683e300420f3c01b8b96844719440788c1f05da295c186864300c2014c106822321de0cd419c8dab079f15ac2b68a4914a2215c42a8a150b522f4c5dd8b7f1802047c06083cf1ffd36ae6e2816502e2060c73880ab076d36a62b5857104d2369611581e09b372dfc8248b68983f0dfc6cd838b8ad6307c1c58a5a9b37174c31e86c10db935be07390509563185c1fc911e93d3247450449e5884238724f1c91d1475278649d82b7120127262e8910a9363107c870494d8c7218fc4a649af8ba2425a4acc61b085611da4aac6150d1247624a9c417084211b24a7cde90fee128a4a6c03500721342217ce7f013505860b091950c8e194c217494b823a1c8a499c31903e524b606f8eda923700e486548978c061b02445c8190eae0b5c1bb86690c23072c17b42918c220a42408c37b04760e64403c6130c550e16301838504863c5436048058856476a3fbc41507f51fb607986a90bbe10ec8f1476d8d5247a4288462f89221a04317475583fe447a376c4931d5d1a7621b80a908ed18b6047845a8b7715b42b585ba8c571db4315862d1e7918ae6dd862b0ed919c61cb8fd88cdf17ac3584291872a22440f68e55052117c635b8ecf0c4d0c8619089ac8b7f17f42df44b782762252245cd9b1349054e344861505e637742cf40f381e6122c28e81531f99122e1a088a902a70d0479980f302a618e42f8848b1f9e147425b45f19e6603cc0a9866f0c723f3c80184b48b8316bc2d58a4a89fb13f44d344df89be273a27ec13b13b1137e09d899c896f267c09d89d0896b277409d89aa8917400c0a9442fa2be1b621dac0950c0a480a079c0f31d5a054a079c63f211a03cc4e6906b02a63ccc33886570c720ed48f988a4876b24dc45285f10d3a158c8018a0f1336183433e842f1b4a147c1bd83b4885f0b6411e880f101a201c3ed8e371ae2141c3e943b593e22afc47e43699d663e8a188c3691be503ce7c183b502a610bc1d083931e6619c450785af20d617c434e87550ac6195c50389371336183433e851f13e203cc47e8239056e20143138fbb0fca1f8c188835309fa38da217cab102a50efe31c8d6681e70dfc0798de300a6013c16743b5a0d6281c28c8a08861f19ec6b7415382a60c3c50a439d83760942187c30f0a4e054c501863f1d72054c722435d99fe15d4663431b8cf63a7a164c0cb05360b22187c1530cde2972181c67706350b0644b8dd68577149c4d742b99b5237a20a9c63f1aba054a0d0c399073626420a9c15311520aec0a9866f0a3a22d20a9c2b902a63ccc33886570c7e18e40d08893021e13441f383bf0c7e043c1d98a2a83430ae479981a102a2267a15cc30f0581054e79982c105760e7415c82c1057646342e0918d0a723ccc16081a10576054c33b867105da195c26b8533060628b418dc8111dd90c0e34f867706360d746d2880f101a201c72787d70f82353c181842e8637124426b857b085d0ae679982c103420aec0a986770d3e19c417686570636135c29985310922247415c89530c163bb42bd87fb0ff21bb46a78da506ba36ea15cc5f102a2184c11e83991e4e0dec15c891b157e0ed218dc2c10576147450b42c182a619bc16085330636288a1dfc67709150c6e79982bb02a60b04297891d0636043c7db83e70c7e224c338866f0cae0ecc1df83a9015a06ac0ca43bf8cee))) (q (q (ReplayFast.packedGroup 6 0x2c9427d84a9153104f60cc86430c9e15ac58684cb1c360cdc58c8df3162a0c6444c818f028e402a01dc03b00664032081c065079a2e3c2c787e880772f1c0368af30b7600ec57e8b48807715c4579856b1e3201b45e38465016200ec6e880650c8617642f086510ada2d445a78b2f16ba41d40db8b470b1e1e3c36c837316b2275c3a1822307323e3a01dc57115e615ac78c85bb00da00cc6e280db178e119401d86510c7a190c327876d1ba2010c0588065079a17642f0856d13da2d1c36c8373027a088c057828502061fa42ba8b8f20ea2e2c2c7878f13ae1d0c1cb81f482071194019806d1b8a190c327856b119e14cc29788c911aa131c081848113ca0b1479b4b47831a0a7c05749ed80ca15ac2b68b33166a15d427d8ac4827b01b40cc8afd032100ee328863d0c86193c3b68af31ba200ec03280270bc215ac2b68ba517262d845a38c09183a06dc1de85750b1e41d446c8ac50f1206343738373027a27b22ddc4230b752f1e579806d0066371406d8dd1008201140328465178e2e945cf83bd09662f4686180fa978f03dc06d8af3008202c45ff901b01f22b4418c90cd04622f442598bc697ff2bcc022871b0e2a1e343938bff181214fc0cf4bff81ee01941de83e920ea12cc5688c1d084216ea3bbc53f09f612cc3bb80fa95e703045798e2d01862ec45ff803300da371406d8bb90a7e067c3938715203612ac25987f7175d2ffe019806d1c3a3712044c0c1034901960328dab01112fe62008df4978710146fa4b998e52067a5cbc56b0ae22e5c78c8e52971b08d46fd4b718ad615b42d785ad10f52bf601a8b8c8f8719a43e1408980ca2fe40444af3818202ec57949e989621652044c089202e27a457e8a3a967330442228b0695fb02240cc8558951303c471f49e98112405c0cc855913d12a1e4f18a089507030c8254a358bb2177c2364923982e4154605491597322ce45e1484f8ad6213c70f89f8909f15ac2b68a87151216bc54143df8aaa1b8a044c08907be019223fc5df0c9e142a1efcbf915f909f606e834281132dc40328b110ad615bc85c8bf916fe300c5b2821b004a00cc2f085d30ada15c45bb840f1b562de40448b691b362ffc062847f22262cc406f8dc500da245413e892307be089c82143df8ad6174c2b78c1f082628d41ef447f818a1e5c6d58b790ad615bc2a3847f087a0f8a044cdab16f22ddc5bf854701122dac34a855914750226019856f0ae22ddc04480bf15d601b401080df166236ac5bc8dd10196190c327856d0462365c2098b73183e13342588a1c8113300c5b28dd116ce032c6d58b791d3e2dfc5bb840f0436009401985710ade0224575806d0042036c06f8b31023a213c186831916d604bc8c4408996ce00bc5a68b7f16ee103c5b2821b004a15ac2b7806901121bc471390c707c502265a6806916ce36ac5bc8123023a2dac59882311b2e104c60f8c07087a1bdc17683010112096c5b74c078ada11144fd4bff96d62dfc34a8bfe980740bc5b58b7f17f215ac2b88dab1d3e2de434a8bff1e3236a40bc4bff9b36294a5fec2351b2d231e0d588c697f7190c32781b5030213420a4c14903692dc60328b7117f3106c8774149828e05225b8c0990f352bf60b88afc96b7060c87347118e861c425a0c4fb09661c8a59fc3e7163f17642ef847684ff049c13f4afd8bbe15ac2e9856f08b20f8a568cc1515a212b42578b4095a3301c2598b449233049c77f48bf806a039c80542598e16020a032c259123222fc032879b8bbe1764239406597fe2c7c5fd806501861e6a032c065167e39940198de916b6246429c909f0f3739d45b84065963e2fec0198259123214e406f8dc500ca01b457e8ad1017e0214383879b210a2fe45d6c41710112c7e12c8919117f153c6014259923214e45fe8e7516e2048445f825916b62c7c59f80dd175a03ec5eec715250d2c7e5ee803501be37140368b1f1cea2dc405a825916b6246429c8bfd02421c225eec2591cea2dc457e80bb17ba2cfc06f8e451cea09643278b7115fa02ec5ee8b3f0dee177c2e9845b0a223d842f088b901be00cc7318dc497bb09645ad88bf1cea2dc45fe89190a722eb484f425997fa39d45b88121123214e474f816d02d62c7c5ee8afd016a096403390229dcf38a486b48bf9cea156448c48b9917222fc462851f118122fe28d852711a522e645f88bd0a3a22e273ac5df0c9e174c0b881650a22116c5ad8e7515a22ffc27d89f49ceb39d448c4bad895612c45d64edf8176427a76dc6430c9e00d401c84cc9d5f177c2e9863d02e205cc22d86c114c13ab60198ede9b931c546e44b8d81be371248ccbff1d5a2d6c27d85df0c9e142c2b585d30ae218f47578ebd1ec21b040f28173171a2dc429f89189d5f177c2e98eaf08b6193c767c50b14c1246655e898703962462757cbff1d5a2d6c27d85df0c9e142c0b88b710a7e289a756cead02d62bf2756ce9f163e2ffc0b28b710a7e425471992869d5714fc8964e9f806637a25d6cbf90fef15b42b787f684b3094c12d8259171a2e145d64e9b89c2125c2714dd1844a0a6c6e84e8f84ae3a2e03480bd010539fe3fd86969ceb15546014e558bbe174c1378e549ce304a48c44e6981860672732c4ab0ada15bc25784b317fa3b045fc4bd5813e2f5438647618ec20d1a72dc1851c1939562298f369c8b) (ReplayFast.packedGroup 6 0x1941e685df0ba6116c3b14043836a052480c87f706d603bc059803b016201941e6856b0ada16ec0818043061a37cc1118b3116f22dfc60f8b7309622ad481787c48087040c0da814920321fdc1b580ef016600ec0208045016201941e685df0bc2174c31e8043006e21546e88b11161a2c9459084b11b0603fc38e87a71d3640bc0b9862d02ba2c4c1408b1d08b61b04544825b1221010e08181b50b76052480c87f706d603bc059803b0082011402180b100ca07d41118b7916ce307c5b983bd09620fb407e878f001e41a2111c1331b06088c8c490471655088e6c182310c860b441678ebd23e61b7a0fac103036a16ec0a490190fee0dac07780b3007602c432186510ada2cc45868b35173a0cec56889b6820706d42dd814920321fdc1b580ef016600ec19b8df303ea040c1b98b6a82070cdc6f985bb0c7a40643fb85d30446040c5eb83df02e61b02081c56b0ada270c4e289b90206248a1b9c56d16f22dfc60f86951389088e5c28ebd066e16ec80c87f707be2f5c56889b883eb0cdc6f985bb20321fdc6e3812d08ae07d45c28ebd07be2d2c18c8ba883eb15ac2b681f5168a2d2459a88cf06e507d611181f488af0cdc6f98b191cb62452111c065079a15ac18c8b9f174e1fa42588695156d07d65e68319174506d60a4836b01de02f405980bf007602c45bb8b4316462ec46e88ba103ea2f2419b8319181a2d0c321864f036907d66e88ba1181a2d0c321864f0ca22e745fa833b063a06d660784cb095e26720a4c36b01de02f405980bf007602c4321865102922ddc5918bb1026a37440da8231173a0cec1ab41b58c86194431e81f50c9215b420b8e77095603bc05f8149181e02f45d880b3164637445d08b4306d62f2419b8319017e00ec5bb813501662c8c02080b10c8606d40c2817d01fe2fd47b18b5f0e2e088c06e80690e461c84297904d027d07d651a8149829203bc05e80b3162e119422b813508420dac321864f09a213b20a4c0ef016602c41b5845703ea119401c87f7164e2c34255813500820524587882f80d23d4a0fac42103ea22fc118882f006e365a417c5bb113220ba45fc1f50b760cdc6f988c9105f2ca4590858f162907d62dd842103ea22fc464882e919f01941e685750fd22e1c18c8b32919304d42108bfb1edd20be19b80650ad615b45868b29162a2c6418c882f138215d4712822b162522fe09a81b50462177c25182ce913304d40da8231208e3b2a22bc0ef017a02cc01d8b1116d2119401d85bb1ba2307c5bf8b7300662cc403283cd0c86193c2b5856d16fa13442598ab50f8a08ac09889e486d703bc05e80b3017e00ec03283cd0bbe174c2b6836b1132115c2a887f716622c445b48b7316fa16ec6e884b3088e307c22d8a6e88af02fc01d84569133115c321864f0aa24364588445796ee154c609436b8c86193c26580ef017a02cc032836b08ae22fc44c80650ada2c945da85bb1ba22b44792844714dd22fe03283cd1177177c2e9845a91332b443b1445786d603bc05f8065079a177c2e984571686301460684b1181a01943b1c4470952297a1b5c53901de02cc05f803b008a01941e685df0ba61fdc22b8b7716862c8c6068c0f0356226474f8b5e81df00ec57580ef15fe0dac3b18b0101722b940d588ba8ec715443b148bb81de2bfc1b5853900762bac02288bb0aa62c2245dc065079a177c2e9846508ae2c1457386430c9e2c0c26588991d3e2ba244cc4af00ca15ac06e834311920f4445d4763a0321fda1b5c03b15d601941e685df0c9e05942888eae81df2b9c1b58b3f00ca0ef45738e9f15d203740a3403b808a019405d80b515e600ec81a8ae50b7637445838aef08ca2bfc1de858f01de2b9c74f8ae901ba1d8c1f6847520351d8e2328aff06d712cc58240ef817600ec05a8ae5006635bc01d80bb15e602d45728dd115de40d42dd8b0708ca2bfc2c7803300ca190c32785e10ca215ac2b68ae9024a03bc57c837113ae0d7c57d818d2122131c4f2822b11b215d457640ef807602ec57980b515ca374457790350b762c1c2328aff0b1e01942b5856d1b522bb42ba8a40807700ec541806d15fa030c01d8b4315e601942b8856b1e322e441b58575182208cc541803300da371405887630e2a1c9c0cf80ef00c6109480b48098466190c327856d0ade28d485b8d890262132a3b1c0c3007601942b88af30ad63c645c8836b0aea3044541803300da371406d80410ada15bc07d84ab216e28d21b5c0c30ae22bcc2b58f1900762e445418dd1174200cc0368dc501b601941e68e5517c61784328876317ea0dac404873311322bf45a1489980820c747c64809836e010c058856b0c7a417c0e7825306fa0ddc04b911713dd1d8e57987630462030c2b8856b1e3200ec5c88a831ba22e840db803300da371406d8041008602c45a38f17146a2d0c1298d97039e303c20b8733181a1c543b6c4af01f51d8e01d80c315e62a0c6e88ba100ca0f3472a8be30ae215ac78c8b910082010c328856d0c7a2f2418582f11312417c39a8763068e41140f68bf5053e249a1b9c69515a504f60db804500861d0c39c87b903e6417c19f85b2807700ec09e8b1e83eb00dc6f98e1b066d051e020804517a104f60328af30b7602d401d8b290ae215ac78c8b130aea02c43fb8415164e00e4032856b1abe04f445f8809161e)) (q (ReplayFast.packedGroup 6 0x27c2267c41f078a0f8209fc069027d0da6118822d04f10d9e059903c8623008c05e8df4861f047420184b11d3506be08e84e31c8220220d6c6770a5e1b120b0c1610ae606b44a486db05f21b5c49d41ad835a24ec0b085af126e2bbc49c81af05bf146c49a41af8cee15cc8c38481162a0f347fa8ab508de134c8f38181099106b633b81611abe24dc49c84d7156a4a141e691871269058649e81af061e06b449d81610dc224dc16f8521126905860b08311127106b618781af127a06b429686e1111224e430d83692006482c8518935125224bc1c98601085619f416c853b156a18c41b34369835e24f40b089390622145c49d43678d4216bc2f4865b1dda15ec40087fb0a061f5c3b785c906cd0c4689889350a4224da0b0c52d127622240b09003125e24dc09d8928861f06bc49e86e3061e388c6b389390c8a14b46ae893a861f252429785311be106be49e85af0ae606bc371836912923a0426d8936835f24dc49e85af0cb620a424b8521035e3a0449a893b1292180421591311c2e186c542850f24f224e41c98237062204e41ba830f125e3aec1b141ad926e06b40d7c515127906b65938935126e124c2d785630d42484470c89250c7e190459789490cee2bbc92e87f9127236f4494888907263a148c38481099e1fd40d68db7035e10746c64b2f964e24d4595c3bf1c312c9e28d89368daf186c07e8eb31c461b5c49489411272250c30484950cf61a8449f85af0cb6158c1b48889074e24bc16c857b0fde12b43e38590834306844948397125d2c9606e8140964727f415b8934964300dc0dc9146963f0b6c1854149843e052258ec21117a92c6609890aa8edb0c5c07f42e781ba1db2084c617223e0fd405683a90566092c12382e7004204247804b1787323c3a58ad1871fea26d2589c9e311852c3e24c8ed8956303fc6b190948b7f01c404b44378d22185c8ec8ab107f23bec0ff8229161e2c443258e73086e3adc23b8423019a01dc2df8f8696233bec558822903fe0fe4348861723b23f1c26383b3021a04ac6ec89e508ed2c3e087869d1ce61342586c5971b012c2615b918482070c64081460f8c1e39621a7c22d069d1fb624e87ec81c7038c8bb49e9823a27a254fcc3b04ae33323fcd1bd153e1fe21e3c3c909420f1c2364b059aea41b257fc5630cd20b543f74afd884236b257dc11b01f1076e030844f20ee076c1f249c580622712376c6a10dd9002e10b800a95f3047c6d0410381ba040a579c0bb1d552bbe3058d188f8717d43e14aed87fe42ea055c43701551d8e20b876295d702d482c4161874e05821e5c49907950c2e079830a8ce703cc3394ae982fa3f7a573c0f31ead18ee31d863d0c7e18e4183481381e6204a572c67f24a12b468778d8e956f1a3c76a4ab58cb62fda54fc65f1f5d2a3632f8ef49513196c7d04a858d5244f2541c6771e6929be5468064946b03cc07149ef884a08cc71249ed8afe271e2cc8e768aff03cc2bf49c581862fe219dc8b511360dec443433586760cd40759150938749a472f8f9e90d70e1c803486990d2146428a886a90d321a4291887493830e0480349b78a8e32c24dac4811c9611bc54f8f7493131aec459432b865619524bace311d35249e09085490339245e20484a9000d021e259909e8017095c043800b039d0fa6387878d013600341f44915804602fc3794911826242d247cc13111d3107427a44a380b601642de41fd8c3e1a3c1fc85a509461a740fe8dd91ce6042c26848d581764292467c407081e34c2464c123018a165245fc5ef04720adc12e464d8c9a383c6f648998312467242ac169024e039c0bd811112323f7c03a90f11abe058a404c11d01f502ae12580ab00fd201e01a8e468fd302e404f4763897e3fdc00e83fa8bef224470585f68da30adc89b46498bd618b61ca8ef08c57197c8b445bb99e630e412d8cc688af17443684291847a0a421efc2d71e7d0dce1bc836b873208f4403433786f618aa168c60b0c4d0b0e2979268857710ac22d42818ac638e213dc44321ad096605691072245095633c85ad1c29088e03380b304b23d220fac0370066178c2ed82b283cb018402f83d50ae63f5c07a41b588262e020aec15905d6455a0a4c623081e0b0a081c119203d03f63468d6681df3bec4eb40438076010c0778171166103be021803b016201941e685df0c9e1784328856b0ba615c431e817102d605dc360851106e203f478c810316ee114c05c8441162203bc0788149150a20245dd414996de05241bc89ca829325dc28e8974820700ec021817101fa05ac5a68103162201ac0a4803b00821fdc2558f5316f905260218171007605ac5a680fd02062c44035804116e62d045be41038ae215ac78c8065079a05c42dd8bbb0ca205ac2f0817706e22dbc2e9863d0d8215b46e880ef08ca307c07889d713120de456a40fd808605ac01d81710ca217840bb83710c9e177c28885d30c7a1b0403286430ad615b42b88b69016e03145888b7701de11940788b7301fa12a45bc8103205e368c0f290150672371c6f08bef0576271a081c5d30c7a1b042f0827b16ca0954489854f170503f65b785e10ba603f413d8b6504aa23a448b837911f103f632186510ad615b48178da3202a0ce46e38c1f136903be2b8856f1d59010e07780bd029206d480c87f700862ebc59b8bb50962) (ReplayFast.packedGroup 6 0x1f5c2d686090aca19242f687db0c4e0a1c4a38527126d122e2458a0c896f0eac25b4b63914a22d459cc51d11512046135826323a21bd4408488d8cf619e450e475b911a27dc3ad89f0911b223451e852714112236290852514250756275854f1882081427582150ce604c47f8854f111a075230eca5904d3284429389fe83ab13ac09884f11d4a109410286db1672038407a891f17f20854339861d04d2134c36c8d470c8e19d45eb830b038e07548a38b5f145e3e5c5084b5f980e291c7c88a0a9673154c0bc4b1d86322c7253ec299059d22362378ec3206230a230ec61d059e309a102c2050ade15b42ef8ec1111a153c761488d840a15b4619888d1d7a177c32780951d9d2236102856b0ada04c40b6888d0a72153c2a9867317f23cb45bf8b0716722d8c8f08bd2911b17642ef8b5e840b05b410244b7914a226c25b88b28deb10748bf467380c230c2134c05500a213c2102c1770409085602d805709e1081610284251879081627586db179219cc2ff80f30c72154c2a7853904a604c437b80f509e23fc400d805b00c20ff420e8ea506b2161c1348ba31ec611bc4468bff033a1cac5b38215054e29f41024215842a2eec37a4b67804e008c5ea488d974614e46cc8c05111a2d9c5fa8623178611040168f7118492f26275854f17923106488845c987b04c42784c33884a16f4618c05d09e12f262758bc90c8a143436686db0aa60e2437b819111712f263538bc897af04dc8ba90bc97930e24071421b97922f5c661821b19dd30b61198b2e985710ac8a04c298baa3b42602ccbb185632cc6028cac984f17449204c218cbe1fbc73f4195874e06524bcc9791215301e2f4865b1f3a3bb25c7c161127d25e647686bb11ed25de5c7890a88e33764238427592fa25dc28c897884cb09d41324add99da320c7aa8c5095b3145c84c4ad595b22b7456a4c0598c611146034b058a9e2c125d1cba318092fe65fc90391489305608c811f184231946388c7504b631ba604cdd908d9301e259908697ff301c5ff4bc997ae2f22603c119023e31ac3118c7497ab2f546184b6798fa309c6558b6718bd22364468c7f18522d9c6304005888e00125d1c0c1174530165d180c5017a30a2601c889056e221a591c9e116de145c59148dd88de105c5f14649926a28044cc89cb0c92257a46dc9e111b60adc28b88fa91b7145c49a48d991ba236c2d688d891bb16bc46e4bff8232047c6394bfb80d62de25fcc5af20492fde1d5900320810a0e061802d0232433c1414bf598ba188c6314bef838200825f1c61b08e611bc21983fa938b030c2078fc8919f030c0ce872b0e5a1bd44e288ce977700b45dd4bd1923611ba5cec0c11739001e0038b9c970f00e42374007818a2e1a002c007000a2f425ebc21f042e08745e68cc897ab31043118c3c97a3009c37a8701088e420c0068ea0800b1c040024bc997922f361068ffb04292f2610c822119892f1e0138df69787324c3118ca2977700c40178c6894ff110453f4bb5806e08940314bb187ea384a5d7c28f04452ea60339128965f00cc5974ba59a2212bc6364ba3974602ec0618c329747309405f8c9897430ebc0ca4b9f8066031c0314b9d9e5e312c6294b9391360e5c45b41b3916616bc45641b1836206cc0314b918a96341a0d0c1a106410aee15d848c96472c8c47d4b8f856e25125c5c61923b12e1e05b8c4c970b113c83e4b8381ba40a25c0c53f1a7904a6094832702292df6146822293d300b44f44b799bba026a5bbc8490b5a21325b9c03117852dbe48182b712792dae1c686e296d3034c2464b6781ba3d125b2c1ab16c313ec45444f3882e12fc09584f296bf254c27643318662446a5aed12b0e262bb2195c6f701e60caa5acc0f305fe195210acb59042a087c1088cd6842b2d64668821519dd2d661098221043a334a5a8ccd9042233c25a7c32522d92d360c18fd096973d7c04b4577823e15da127c24f00412d1e33685fb1fca39f2266c68f09992d162d78b94963b0a2c58e432b89760caa54fca9f088a11046214a9f9a6a111c62345bb8b7630b454f43f38c360fca4f2c41b091904ce09980d71d2920462b585ff0bc91936328864c866f08ec19b427d8bf220420efc03313c906ee0dd81de835f0374206827d092e06ba5a1c8a7116e14cc4544b3fa2561c4c1f54b35805a0ac404d80010dd12cce0908e2e837b16040de84cf0ca92cc620391c908f91c1e3c8870690a306e414e8037083e16046ca82611b9a41fa3a3c0c3088a2bcc39387290e2a389c7a8901a81d303a47e845f3839639ac3a385f281433a1c05080610919028e0518850965f032c0314b279baa06fc75149eb806e08a403149bf84764a2a242c487090a018a4c6c5d50ba200cc01c84768aeb199c335898c84b7096c2ba8904932b321c64586231919255e0568ffc9263175c2e88df8925724ac4f589bf072a255a495c92b12620e6c4ca492b87320e5c495475980c23dfa152c2a508c2179217bc75905ed2aa607982dd070243ca542c21d1f910d8e11e839906c5262e2d486349307134c55a415985d605641b648838cb61eec3e085790d32071c19e830a8ff30cfc33e869a8feb1af435f86411e1118be33582d70c5d1b5e02f8ec88c63064c0cb81a7022917268ec888284030b5c140410984020422281c983131619ac55444e38a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x13f627e8a0e8c2320643ab86108fb7034c5a542fd85fa1f6a385c1f705591b3e032840b07fe302a33fc9d90d76269a2dbca0f14860f444fe44a78886223223dc033170d114e7d4890085771a7c33f8e971c050a7e53b83d1158909c64ec8399128501e66ac8b168033006403c82711d7a16da138c0190bbe174c1388065079a114c91c856b0ada1b7c609847b121909c603c80d90842006403283cd0ba605dc15d426f894e1ae200cc01900f20e3c2db40e3a1ae1c2c892401981c6428c36f807911ba23a400c826f1625038e46e801900f2201436f86cf01c6393414f827081c7006446e88050dbe1a2c3538b1d132a038a402c0791c46247430f829f1fde2014530499581e61b7c36786a7085911ee829847b0b51237603c8995015a23724cac16d003205cc5b1491d85960e0c1db48e9826a383246ecf071ed213d22dbc5b72102381427a426f84de2e0465a426f8a7a152c65e401980f210847be842b003209bc27a43c7852e0a842f2426f8b6e2aec783401984de357c00c426f80f2108413783c711ba02b478384f491bb48ac0cb426f80f210847be843d0dc640b402e85b71e0e40cc1378f731616426459648d988022cfa46bca3b123a298a3f8c78707d90c0639387290e2a389c7a880fa8367037480d40e588563b0a03cc1b302561fc418080e51d9a447403c89fb0a7e2c4a3f8c1b3078f04ac81641b382e60f1c0d9875a878f06cc5b383011d3a235c180838d1d2205dc74e91fd02da0f1a0d9c1730fe22d9c0728301036623a40b78d61003106ce03c8e9d1626152c0d98d3e91af16d477c82291ba90c0637090a311ae2dac371838f070e03941c9856d0ad60c0246bc6e116d62c74353868b01c5233605a819c866b194c19a488d88022232462cb11156d230e1128a7c85cf0484173476d82321db2460c5ef161110ce1078f4a87e710cc1f9474f841e44321e5c433079517c6306874e83bb19b42f841d983ba07622bdc65b0af5223605f8ee6829303140a4480b8d5246da311c5e31015160e61182571901006600c88d7119a14744614473975e33ea00cc01911821464462442d88de1e6c23980391b250c0646c88dc81cb03941808e9081cb05dc07243c7974601e44ca85831c4e1ca45ff819a81cb2e540b6851314c205cc5b383c7085a3a745ca813102da0e3437b80e50d1e12f488e89fb153e16a444640e5871a45dc07286f7026213d420b84d0878f05cc35a8131223a2e745ca8b6702da144c5d18b25078e36ac75e838d04361bdc03280271b3640dc5ff86230a7e02b47e48b23005a2cda1e3c6a5078d2e760b98b6702da2d8a5cacb6711d304c4474845c911b32fc29f888c96cf10848804b6388de12fc0c748419d6a42b4268483f907e21047e4466f8cb219ba540ca8114792d7e67d8c6d062e33c23cdc46f0f3612e2592c68b0dc1086e5e6821a963b1ad43714b0580d62c92568c54b1cd127ee69e8f6d1a2110b674e841d085a47f24c0d1ab0af1188e6078bb90c4630724a9c953187e11046224953888a111c69942c7858e0b1403145a993f216a44fd491f807201cc1fa8bee90c317a42f78904802f005c09884f11d66359c31c861b12a6175421a84eb1fe2392c845826d0d72218445c48dd9136221c4478b951159234e0668e92911b32fc6898d4518f6323469c80c1010d21e68a683ad1fd5115e35e86bf0c72115a152cc25191e325c64a825b193d01de152807690eb02f405f8d0690cb06ac2754861a112061446e4811860a079a17fc2ff045e3d62250d13f094110b622e86011d3a116421683e08fb7284c28c8a068db306fc10146739a2633542c78d00800f2e7400346278426336a30ec60710ca145c43a460790c221e428f88728b07160c54f88d48b0730e46248623188d154e2a58fc8896f12943038a12878f0e34071435da13231620eac35d1a2501e66c38ca0802f04c41e3821503aa04c430d801701c205b47f8846f08da01d474984351bca058a00bc21503aa04c430d86a70ce63fc4278846f08da109400b85d50bbe12dc03b40198a46145446940179bd6186c7ed8553015e1b3400c801700f2080c4a990dd08d9154e36c86430d4e37ac91785d700ed12d6617909918a10bf629185151461075609883c70262075407080f501e605340b5816d0c4e400c30d86a709a6154c17e818b1f021b646198bd71fe213c433a8fa508da10740e385d50b062fe45af861c85fb03cc30d846f08e6237401c83c91b2636120eac1d50a9e13aa0eac1d505fa186c25a8f37085611b4324c1311fe112d625a8ff3031d0bf609882fd078f10842a784ec85fb400c7f58627096a07548df81790c361a9c0c78191006602a436683a7072203cc07882fd1b8a0f1c32a46278db613aa2a9c45d1f1210ac20e8ad1078211b225ac55309d510c64ae896112b604ec4b7424f82362c7204bc06f012d01fe218807e840b174c2ef845282b309340ac824e83ab075404a8204850f12d4509420583aa08142758b050db604c40b584f11d4a46fc1438bf902623fc4237861b08da13c4752867309a618744468b5f038e3d946d880ad16c50a1e0ea8b0509d604c47f8846f17ee186c23685e3084e17540b591bf09e23a9420e84250db61a9c269891f1ff2161c40886410cae36047468e6d0c3a223424585ad0d2e2004143898116c50a1e24587cb0b26) (q (ReplayFast.packedGroup 6 0xec2ec80390bbe00cc23b40f18a7216e401c8037006a01941e686430bb20e7443788bb172e03c442f8b7109523c942e440f18d9e010c0328027182e2d243288c0a807714e403283cd0ad6174c2b6863d01e21b041c585b506e2153c01d847f0bc2213a23fc85f00ca12a42238177160500ee0328b7f182e00ec20484a908fe1fdc2558b3288ff019460b84090076307460584ad16650dc6078863d0ba61b0429c8065079a08141b8847f109e05dc446447f8ada15ac2da85d90bbe2dfc2368bad09b90dc603283cd040a15b42b585b506e2305c60884a9088227c21b8c065079a081442f884f09520dc2078c0f108fe01941e685d31bfa153c2ef864f0a16122226ec065079a40dc6088b490882472a14fc29f0b5629d2244c795121911fe2ef864f0a1601941e68205096d0f4e2b5856d20550dc62208c0c81e314e403286430bbe193c2b5856d0b6a0f4c28580f10fee119425584cb090204943ca848516fe305c106803b081212a4090861c81e314e403283cd0bbe15ac2e9856f08fe12243ab84dd02d605dc6e280f106e111fe2ef864f0a1615b42b585b500ca1e5460b84a910cd0f4e2b6856b0b6a14e403283cd040a40dc1e983e708fe1e545bf8c17182200ec254844114da29945338a6910b629ac32c86790c1216443e387cb0f7e20043308577238d0f4e03283cd040a15b42b585b50a720f3c1e987958ad615b456a885f14de149c28e8a7487a701941e6903716fe305c6088c0b007612a422083bd07a61df43ca8bee90cf30742ef864f0a16305c32184c7181612b452f8a930a3e2a5242ec06510ba219a1cec035007216e476d839d124615ac4378b7114de21fa437cedb0b7200e401a856b0ada21bc43e88811c3e248a436c0d90842386a433c90d10bf15ac2b68aa50ad615b4553461d80ca009c60b8b2900561652303c6070c3a2a5c292885e90bb12a460d4651895227a22f0c17711750f462a48c16873b01942b5885d10ce0f4443643718bc219441b880650dee3ce45f38b57167a2fac20484a91705013e02a804f09190996132839c959f2b3c51d4845908a21342d58848982722cc24b88a496a310442048d1694e329c45a84c0f911e22cc19f88948d3719dc7da869a981318048d0427784ee0c82603c44f21592f3652c8971067e26aa5e4cbfb17923eda5aecd071a02316467f8b5d190d189e110862692cf28ec5e6896684ef19dc34189a884cf099c13b85e4980b25dc5294bff881a2e0a5fdc6390c7e132a25cc4bd09712fd62a08c9a8b3316642514bef88fa10345f74bd58d262f525f7c407081e34da135c26b1186071221bc56d086d2f5e1218dcb038a3da47838bb497ab043c78e8db697633af45d841af8a9a06ba120c2411ce52f3619f89a097933b4c48d4bb18486180c6138c290bc904de09b84ec9007105487f45f58dc6422a12fc1cb0bea097a308c6690c2118ae315893a82b72554801861b0d4e10d42f282450482200c5d8815a978714b45ca47f98cbe1fe25e0c9e1145926062f489808a1312542844bbb93fa49a44ff4bb992c2284419f899a974749a45d18a2e975f0adc49b47ab892a1eaa5d1d26724d228825cecadd19d118ae5ca8965145a267c517862b14552d2e2d68b4a972b25944cf833f145d164e3408592971f121460445938d06164a26fca0509be28825c5c99f140e04ec5174b8796f2250a5c0c2b712712de65c789448bc716bc60342bb8aca0aea21cc4d72509075e2ed85e30752075c15583a9229210e256bce99238d075e1d481d708711b1e11e83990d8d2b5656a8ad696d7056c40149b993e204ec4cc45938cee26e2084c6910211096633c81e98c1216b42c9859103d20f9c12c410997160422143c28714b1075e0eb914896c70b5c61042818f82197c2f485af24b60a025a5d26d22e2230259fd1710c491e4e05c87931e5510ee2d78634887310ec21c81f500412c5e6948c77095e34aa1b1c39924c60d8a3f9cb6f147101e61cc80790fe5093e05b824e8553274c51f8399127907de0fb82a895bf14ec56f4a718426087466a45c197f2290c2e08a5289b72c5c52f84db14e12cde53b8a12966b106c75a4b2d883645fa125c06d208207ec010407f849601fa592c41f13d52c7606c8f86962f136426a8a6a962702cc582cb051faa3caa18bc31715f52c2e44788b506f2226a584c5af10252c061f283e300c2419a158c2b1166a1ba438680031e512b7e6848549193906ee7f481bb22451ec608c819a80b7016c3d847ed81e63eb2288c0b516f10c2e1858fa50ca61fb4288439d8bca01c41ce470b848e1c2a562c65b0d3126564ca8a868a13182c6b68508956f158c35182d7231e35520dac1b51ad52a7e2988ade953b24141e888fa94fb180c35f42018d46080253dca7b140a136c51049958dc2265235fc6e10d7d29ee26c84d5142129de47e837b139926de53d89b693f727ec2a4854b1a4926de53b89b7196d29ee29d853f0a7a32ba53bc5490a9634ea531c0b517f526564ca8a6286fb25941be890094c732f42a48d4093f7329c2a38ca4932b14ec29f8cb8931328f44e9837912cd10b634580f30c3610b227ec4fd14a524764d086bb13a523a644a89891135237619089d1133e0544517479b97821e6a446c065088e11045804805900a2a7428b8a6a900b14542908a7a8eaf01941e680951175) (ReplayFast.packedGroup 6 0x34340908549017606743948e270332341c2b0840d21b6078462c81871749160e68685490332061c2ad8c59016a078227fc0c3016a341c0ef8c58878f05ac61c43ad977a048408f81191a1a33c463682f1925a037c8a68329064618ec25d84dc839f14fc4664103887a08cc11a8cf1045e331c1148cd5020633fc2238c39059e0bc439a8b98820710f403081cf020615cc1f242f19e6e05dc1298cf305e207320e7c0610e720f9474e81cf00ba1bd485a8daf096d073e119823519e2047c1178cc7004a08a466a802f041a01640cc8d0d0ab63e1c683840d01861bca081c233045e331c1148cd5036e083402e80590332073c0e8825305da3cdc0818c38859f14fc68841038206095c592841f010200cc6168b8d0b76328466a8cf102da047c64386f701ea31b400e80db06320f747c6843d0dfa2352081cb250102324466080bb059e16ec663816d0b060eb46278033171a332c08186f718cd0eb61678cc7164a33041458aeb01c638cc2228727199e2be4665927f1d290b3e119927f1bf50a8615084af16650a862a285431a3509362dc85db07060eb41268eb11bc60a841c182430fba08ac06c82ce875b0eb40a7c2eb029e3a321d6c3830c46378c30286ab075a35441e3837e875b378c3558591029e0dfe78380f483770dfc0dd89710a3a25821bfd1e512c90d8e30685ad167e49b2181c6db1af906ee356896103761b6c3ae82f9108a115c75983ad12d22594492837506fe25ac4ad85630cce1a84249895d0d0e224416c8d76837747944b2897312c21ab40d5896d037618e431f866d12de25a42d78aef12c621f41bf86b50862156c2ae8893021e0c0c268839308ca390a159cfe90b4506ee4b78ebf12da25944b989610d5a20ac0dd896910fa16bc1bf8aef12ba10c44b181f906c506ee4b78ebf12e617ec803886b12ba10c41b1918d075204240dd80ad0c3e45bc6a9910705650d8e1ba896d11ce17bc492836309fe0cda43ec87d12d225844b9867710fe259444781ab0a36257c8c391e7079a260a43fc67724f2257c94284d7236521f636d845686ff0e1c1bf897090f7185c6ea85091ba61b6243bca150cc228ca17ec2fd150121be222902090cf1ed43d987a30e4e1384022c0450339218e25984ad18f1217e06e831d01f1217630d922d1ab9216e71180170ab5204620a82f28e9710842a784f48d630c1440890071e7117e62fc86b10e96097242bc0351ccd21461bb83de909f3f3c1d38647070e45aa422c6db1eed18be4f9862f0a66201640288a28c5f27f44f889f313fe135c3408bbb1d0220644fc87c110d6401c53c91271a96272c1ba895f0b4e18bc03c8db9072624d40dd88a2900b47944fa47f782da45723e1c2d706ee16bc3e147f19d0227e20ddc1bb1fd208ac91447ed8cb219dc91047db8cee1f4658490008f8b3c6c70a47bf8c261a6a1cec67907391c4638891248d6317e435846c78d8e237a348c6811cb214cc24a8d5680e71a4403941dd838e07723cacf8121460fea2eec5dd0bae37f47fa8e4a8c9f193c49b4757890242b23aac0b907d11d464e8837b12011b3e507851b14591b1e465853311a1198628d8a028cab03cc81d465197162742315c62b171647dc4e8464f925e24a409d89448c870e6449d463d815a04e41c981928c3b185c75b8fcb07f21d5424d8dd881df169c2d680ee897312e44e546079b7a489c4a144b9937227fa014c0290971099e014826682b700a40ad45e580522d622f0c0290ea1177e01487ec84cb00a413243c780520f1a2ecc0290fb501de01480768ba700a47ca432b80520caa074c02901d117260148850837b00a40de45bf805216fa130c02904c116e60148dbe80fb00a403e45ab8052485a2c8c0291ee501c601480708ae300a486f446b805211aa2b7c02920dd0c1e01483068adb00a47f6456b805228d2285c0291b21142601485e489bb00a432a448983da337a23fc3bd07d90a4e15b8292889324ec1cd899e87a71f4487243d194b226ac35d89dc86e30dc445243cf95ae19e4304926a873b15942d68b6287172e0447f43719166135c45343578a66142219bc6130d8d0cd62698ade849700cc12542b18cd22ada152c64506690a7e2a88f9a840b112459641e584f20a920f0c12112e903c620c89ec80cb0ff40f240438c8e247a01dc5f9066d00a631e85d30bbe01941e680290076010c0b9816502e21b04700845b0c0d010e01d80290086154423d404381e200ee1e7803b005201941e68eae807700ec1e780290ba618f40b986c1096d00ee0148065079a08142aa855110b900a603283cd0ad615b42b8803b053e014c01b80390b7200a460f8b7f10ee21ec3e281e11d7a2214292875710c500a614f856b0ada211414f85b9006a2d240198b29023200dc5d380390d9e010c028802900a6019484d8b07172e0ac4186831906ae2f4a184c7f10dd10a7e01d8065079a0c2414f8b6704090a7e01d83710ad615b414f4371861200ec769885716fe0dc45b38c1086e30194220854b11ad0c2601d8065079a15ac2e9856d0c7a0c24567837111760e2c2918515201a38041ce81770d810e762b5856d15962a842d58ac68717217c1844371807615b42b58309053f2b3c14f85210a2e0dc41e78a990b562a6a14fc0650ad615b41e9851506e20f3c14f4371879e2012184c30900762dfc1e88a868077))) (q (q (ReplayFast.packedGroup 6 0x30c663802519aa00bc0068b911f9204640908c6d1a1a037c47c863b03aa462c2c485a115990cee68380c3046a07bc1168cc7004a0164030805d1b1a3354017820d001a2e447e48119024231b468680df11f218ec67f81d50b1229fa18eccf1027e32841958d07018608d40b681ef045a331c012805900c201746c68cd5005e08342a9800d0232048418e432b99e208d40b6827f045a018402c800d027e328424684510b0e0754688853f22aa2af427d832382d6321a18ecc6d09e6343213fc00d178907be689800d081e102c6838bc519fd05b66888cf1027e328461c80bb045a331c012805900c201746c68cd5005e08d4689820d001a09fc686816d0816073647c8cfe82db0834678823500b2018402e8d8d19aa00bc1168cc7004a04fc6508c39017605b46fb8ca1001a012408c812118da343444c832501be23e46438feb1fee33fc2558d010ce607bc38383ee82db04fc6508c39017608b4663802500b2018402e8d8d19aa06dc01782351a2608340068cfb039a31640b68c6d030e3444643827f1a1a23e467f81d503de1c0439b905f051f0bb437b427f824210442a18fc882db0164030805d1b1a08d41168cc719aa04fc6508c3919f602ec6898119063a05b46868ee90e3603fc12dc4af1a2105b608c8cfb187202ec11a8d1300b2018402e8d8d19aa08b41068cc7004a00bc00688f919fe102c6fa86f10e361cd442f910f190e05b42dd41ef987201a405d9082839b02ec66a802f1a26019c147907b0e1a1cfc0f781f1061a0c742c6867318da1d8c68681210c6d04fe02c806100ba363466a822d027e05f40b3817f02d2316461c85bb08e504fe0b98cf3190e00340b1822d198e009402c806100ba363466a81b7005e08d4689805302e230e41b485bb00d2096c0e68f3906b604fc5bd872507761c0c0ac8367030a31620e6c2ed039a244c39984f72151096e6798e9d1b86096c7d84223968234420b1c01118da0374094c165190d040e6438d1109f60502008c01119e22ef406f81270206060c5a6892d1b3a05c4195832f1872343466a8a71024600bc0118183024e003413f8f99016203246838c591c7a436a081ccfb02ca321c06f8127001a03d40b989211dae33cc1af82fd0eb6455444d4011977a059464380df001a2d6c67d8011125a0bc40b983231a1a33cc1b6835f1a2214ec450401181be2d6c67d8165190e060462c8d110022043c909817102e648d461c8cf309f602cc1af81430e4a1c3c82c828500eb112451940118302316406f8b5b19f60594093811502523354147817102e630e467984ef0446094c35885ba801b00346368075022e004468681211942037c08181ab0225040e00880751a1a040c6438d1109f6048465081ab0206144c454401180ea00346368bbd0022328408f8cf101be058c03a8011022e09b2008c1ab02060044643426781d614344544103820605946504103820612ac0068c6d01ce01d40248bbd023e0eb42c18cf102c713040a3c4bb060d040e0068c6d00ea045c48c826c80eb00346368539067634342738ca10206321c2ae807518b2051c466407581ce061c23088d300ea41c48318daf02c6120490288b88207139c650800d18da14e409c85571a2213ec3568c590206063467d91bf015a099c0ce87270e3e1ecc0a186430a6d099e65080bb18720034636818d19f604e45de91bf0902118423385db1c22099c679835f13a1040e19d8d0d001a31b409585570a72139c6508d110d5a31640ef820d09f604e48df848108ca208441188bd1a02040c68984051f92176c18f88b88d5b02d438445578aba139e0d5833b1a1a15440068c6d0aae12fc2738c8710aa11ba273c33b1a1a00462a88d071a2200346368557097e340420084e7095604ac86987b5136a1de486a80108aaf00342ab8c6c8677003463686230676155e0d5914c86770034636862309a6155c25585390d5a1384204833a8d5b003463681650aae321c68884fb0a721e843d6852902e230e4223833b867633fa355c42313d5188e269855a802342bc00845db817602d461c8f3718b100461ee8cfe801b004400643439a0e10346438171187221d403484451c520212008c165190e03740088d071a2213ec2ed808b82e230e2008c5390aa23444686811d095e022c67f84a908122e0c643834300221e04223820582ce30e2045c08b08ca34442a88d0d095e047462c8165190e13ec4bd408b82ca34442a88d0d01ee13242578c8709f6081428788c6801b328408c802d0a7234442ad855d001a188c62c80cd0d5633fc013813102d605b40ef8c39041a02ec57984471f921ca420583ff1c4e344c680808b211e16ea355c62318b20464098816b03be30e4106802301762bcc39687571a0212cc5b983010d0f040c68946238232073c0a3c7271c6605ac043d095187100366508c871a2214e427d800d010e2c14680846518b1003606e8119016a31642328d0109662d0400681468bb721d403485a3888a15867a180848aaf12ac68684a919fe0cec6368d110ab6155c2648165180e321c61c844d89f601a44a5433b8dee2484079812501be00d45de855b0aae06ac0b28ec502e205cc20d8d9d05b633cc7d985df1dca0cec2268b0e861f05ac68685490242066461c80bb033a1c9c71985610ab60c3c84a8c58861f1cac3d1818718da0c3c2328d008ac3) (ReplayFast.packedGroup 6 0x46c09a8723028212ac3928b190e0633fc853813f9f32341a067cc39019e360a063c065001a0b3c45540978262453449680df01171bdc6ce84bb0bbd021e7c98f2a808b1c7438a87a70e4e011474d4065812e32840458065061e321a032c08718b204fc68380971942031c61c80bb011634340328c6d023203742328d011b921c1209fc08b1a1a103404b8ca10a9a031c61c80bb00ca31b40068d11020712bc0f040c7818e04fc38e87a70116343404b8ca100ca31b408c800d0206321c0d78d0704fe33fc20485491d35040e0458102827f01946368097194206cc19140c780ca31b4045825b1a19022e0458097059e3282045c08718b2022c0638d070262077a063cd1108f201946368097194200340638c8702d630e43a3844513ee12ac58c845c818f04c404b8ca100ca31b408c800d018e30e476f90210956110c58c8cfe818f0194636808718b2025c650808b018e2e7c48d841d1a0233fc2599093026f11d40d94065810e316404b8ca101163444092813709fe077c6838545027e031c5cf891b07fa10742128d0119fe0ef42208b3108fa1cc40ea8797023e1dfc678830500c904fe0438c591a22061c6438097026e3284092808b03be341c2a28c39088a23547138b98826f343409f8d07081a04dc68880971942150c00681e1095621e44ca413f826e021c62c8d11012e32842a181250066022c00680cd00c60ff420a8d01095a078209bc08718b2344404b8ca10a8604840928187190e00cc04580b10186018c68384150836340467f84ad09f612a44338534810f04dc643816b012e328409b8c87027e34440c48c6d0232073c3938e33010d04fe09b8c87029604fc04b8ca1016a003467d8d1102d630e429f819f0e4e1ca47198e27224a0514142921305510516006816b163230e467f8067210504fe09b8c870207025c0814137812e328409b8c6d0232298a09bc13f0272026404b8ca101162ef401a80df028a048408f8d0d19e218ec1988325169e12ac25d813709ba365c17d8354828b025c6508d110a7e1ab209fc097027202640c941298632046479840979a220044636808b012e343409a8165190e04a462c80330192077c48d80631a0e340420e84b319fe424c3bc87b521a504a604b8d0d002231b404581290966340401c84171fc504a604c8165012e343409481378842107420b8b5c8253022c7f18165002231b464380dd012e343400680391a0204fc38d816d19e204a409b413f8e1e1e3484a912b15da30e4683827f19fd04a600880391f6e0594643800d0a2613ec439898d0d7221a204bc165190e004463684af023a05c44178c388117025c0458223190d040e1878ca0812f04a4045c097027e0034081843d01160514650801118da046c0b88c3900d205d458c845d08ca0d720bac4ab01fe1c8a0a2c103087a04fc08f8175028a30e20bac08b020604e400681771b861d646b082fc8117040c21e813f041a00346868123011631b40088ca102fa30e410281750a921cac48b8cff04fe341c206883e82fb00446508145828a23520bac01119420814493408b827e34340458ca102ea1c543938549033d05d609f8d0d0116328406e833d001a2bec18c8cd5045239ec2a48a3a81170374091808b0e2e096c07d4103812e04fc0818ca1023e05d461c8d1102fa1194683854510dd05f665080690a2231620bac13f0206328408f800d1a2205d4636853f0d5a316479b818d015a384467d908b055105d66888103194204e404b820d01ee063c2328d070a8a0a0c8568cfe820704fc008816318da05d462c818519f60c5c38b808b8e42022c0b18139020505d60b88c391a22004463684fb162503fe27d8d10812f340404b8c8701fe328409f801118da03740b6817d18721c5c3908d1109f607bc0c28cfb02ea050c1af8cf282fb04fc68080ff1942025c643801118da046c6888069168105b60088c6d023603ec2598d1081ff025c09f811f190e03fc02c8061001a05b462c831d091a341a0b6c16d187202ec0118097027e047c6438d0100620834688853f1bee4084202868682db03fc006816d039a31640be8f36839b04fc08f8097190e340405a831d1a0e09fc67f83ff03990c765688e352255073609f811f006208345e3416da37e025e07f8059001a05340b68c39012e05f618f8a6082db04fc19e8d01063a31b408d817d19420c3c0b6800d088e07320becc6d02ce05f40bf8c3918b22d7c68884b315610c76008822399420174030800d09ea0c3a07fcd01027e083421e80ff0022328408f831d190e061c62c8d11016a14fc84c8223187211bc2278cfe863b0044650813f023e10f41068205059e00446509021033a30e43968799044633fc13f90851a0d088e018802707fe3f22102c1390022328400680c30176341c61c8d11089614fc27d850f144d03fe21e8d01027e31b408d80ff194205b464380dd0eee34420b6cc6d1a22328409f811b0a7e12cc0b68c59031633ec5ee876c82db02d40e78301078d03fe09f8c6d0236340419e816d18b2088c643817f16be344425980ff0e361c3c84a8204844705b468081ef98b201ac09f8c6d0236088a0b6c13f18da046c680833d030a05f46888b5f190e12cc06e80ff0e2e1c840458103990e01a4081413f841a017402c806119e236341168235027e32840b681ef06560c7419d86731a0e)) (q (ReplayFast.packedGroup 6 0x2c402c86d71f020ebc1658689002e186c353859f05e63e9c36c820308be166c6dc801b03821adc35981b5022a195410d81d513c61fcc4b381e519d6339c6178c1516a200120eac2cb23ca2c8c19a815a815312347c38810814301c40cb90030c3602a41d780ad108a075470380a083ab02b41d7925722222f8a054c197002e0c0c5438197002e0c0c8f280711646065c8f282cb002e01c480181d5035e29e405485b50b52342a0eac07123ca400c05484da835f0d446848ceb172a145c29689f282df14ec61b8c57213633f20adc35119d6315461a8ad9172903de0c6818915b902a628b862a813334140548d0e80e3065c30080710c721b0435c86cd0d161a2404c842b200603dc056894f02b600740b7863081ef065c801884f0c9d026603d8197035e01c434480f701320e5442788f71696275a07bc6390d9a386204cd00300f6065c30d81af00e20a1430086a708561424344820b0d16005c31c8e510132213c4e980f7146d026614282cb013233dc29d8cf481330a141c582b709b212244834071a3e6186c16690030c9e07542f7819723e60b2c7b183930c360b3403d81af0cfa1804353842b0a12400c306928d056e47948d7809904ca01c412881bf08620cfc32f855f1f76169c2cf8db9148102661a882b70c1a17bc11b843d1f1211e431487e30fc21d341498099213212d457a8c3715e22e5427c835283ab186c16681af00f6073e47b813b11f906be485819703aa47cc6028f630726186c16681af0c021a9c2158509046e17bc52689db128a17c43b98fa9039d07560d786891499073e8d7896e835f242c0cb91af12de213c8f2807b145e276c1bb81cf075e06ba0e7d08b0db6070e51d8515142106be4a28c050521056e0cb8601085647e4056815f1a9a116a03dc07b02b6065c8f986890cea18e41d790030c3647944278ebf035e265c4c988eb0d42070a0d7c15b032e06bc03d91f923e61a2433a83af2006186c4d486a323ca070c47888f311ea136428b849511de0e748d788e4838717bc0ef41af80f6065c4228a8680f7400c4d38197200606bc36d89a100f6400c4cc91e50a2e267a0d7c1c32006388c00b81cf135226748f281ae838701ec0cb900312421b6c54389990a42266a054c54517e901ee054815b002e01ec0cb900322aa0c0c54381c30596213c0ea41c382a63afc1c780951a9a18e44ac8f63030a062c0bc415ba006269a03dc19720063acc36d860100f6056c543899b0a2a267a03dd003032e3e041d38eb30db602a40e1861b0c021a9c21585090596094403d8fdd134e2a1c27581d58c9e267453d899f11da14b415b8d088387065c34480a90c361804353842b0a12400c00d81bf0386167c0ea866d09ba455425041d5a35a46bc07a40a98c36065c30086a7085614248018b27032e388c36d8a87032e388c36d804f0c36482c34591310856400c35389a7132226a432789a51336267c35185650cf216b424b825509262d8c40087fb12b61f5c8d480f311820b4c47680a909b906be1a884d91a3a2f0c6a04197805205d40bbd00309f90516215814482a70254615404f806600e423d8959009d05163028508815318142848245048100a60bb8a8703aa06ac0148035006625544248853109a11ec5d085eb08f20d8c414402982ea400c14390030356216c0ea819702ea186c35385eb028a005c2a791f9246a0fcc327862d037603cc21680a905c200a472584a4828b05140d581d5032e15648f3847902a606ac80183af23f23fac92241538bd609a409d893706c628320a2d003035605d40a98145035e28420a9cee3002e479a0a2c1d50d1247cc2f590030356065c0ba8145002e1564327848708f219f409d868923e63e042f590030c361a9c306862d037603cc4f885f706ea29dc0ec856b03d2167c179815311863c3450582790c4a02343f28043110507a62fb83750c1a11e433e86590bd6169c31287e50fc61f043b7851f0d321f4c5c5833d02720c2a0a2c13b0d1247cc0ba9003246a375477d8ea3126e19444f88fa70452070431685f7028a0dd432a41d582ea400c0ea89aa83bf05f44d241d5a00606bc4cd41cfa00626840d5885a82ef400c29c86e31ace073c0bb89aa839f14e43718e23002e3acc2fa83af2006073c4a38a591446293c0f685ad09b2338c1048d42839f14e437185190a46217450341cd859600320cbc19702ea27340ba9003035f14748f28650832f05d44ee419193a2147c4e5417d83d21f243f280ad02fa466411b82ae82fb159430485ad03d21f1c3e483530fca109c15c41778c8a14642918d5d136503de16c8395047a183472e85ad24da07b409c875f0f9a03dc3778295032d05d67e78647074e05d40a5817306d905d61d3861b2416400c0a58feb032105b633591de82c7479458541478afe13720a2c145131206ec58541458a3225c209fca4512d20cfc4d140ab80e202aa047cddf086d01fe047807e81ff10a41ab40e781ce3b12067c581099e1792063c0df022a446c0a340659cf20032008c40d02461bca006c00d018e3284032812d027e031c65081650022343423c8547068500460638ca1026a01940068f990022031c6508065001a033c68380c719420044032800d1b0611140638ca101920d72008c0c7194233c40b28c8701fe003403280c7194205c461c8165190e01a40b1801118da) (ReplayFast.packedGroup 6 0xfc422f815317620b140e781b109d215620a9c09102ce09ac2ac870b09d2246a04ac077002a35a443b405f8c72025402f835907e205160898338812b00cc1fd810709d22fea03bc1c900ee08dc03b81c9142a146c03b81c91406025460481fc80ef0e3c44b863f028a42340a9838f112e18fc6ae86a500ee27d20a9c2010a422a1a0a2c1450402145454341458d4a05144f880778b2201da0a2c2010a2e2a1a03bc38f0c061a9404a9009222e18e430d8f5d02a63d8c0a284831fea441c03b9073030a05e2100c6db063d07260e486c303f907260e48209145e284455f8f96839308240bb825b140e099414185730d86273441b820b106a25840e4900124ce0e6450288a502fe2de20e4c65b0b5e17a433b881b1032393c3eb87c104023e7c2bc902705a23bb456284950812072446442838cb605dc2d785e90c160e3c0d6852f1036270c72787d7079a15e47d581c7076a27c2132c25b224e282a12dc17704b609944e8865105ae0a0c8938a2885071a7c2b192730b5e47fc3218a1702fe22a213fc2b5241109964b2825b82ee0e3c12d826504f306ec44742658d862a1c37084970a3614bc6e18d7b0fe1096e12d82650a5e2a1c55f82698a36272a132c1770a363bdc4e5900913a9096e0bb838f0a2a2a1c44b91270c7e096c28d8ef7157e27e212dc65d0cee1a7c16b8515150e124c361825b11d222b45a18b110ac62afc45786f92512228a12dc5330cee1a7c28a8a8702a20b5c2498abf04b6268c50d8b1111260e74520425b8926146c2bd84b9112627ca0bbc38f116205dc44b863f1ef2283c5168abf0a3627f20bbc1771471014e029824084a3392445b424d88be1422122c8a31152146c45242418d26177a11bc2091465088e8f2893a8437184c1cc81ad13b5082e4cd89cd0d762842102c62f140505de458820523ea05da104c3411d7d081629c81fd871e29f20fcc1271f3101de066807683eb0dec11d85f880330fe400d80190991006e1fc801a83df04ac0da41ed86ee01e20f4d05d138a18a200ac0150499079600a886c8267005409941df802a11c20ecc01516d5075600a927c839f00541634159802a05620d8c0150361070600a864c836b005457e41af802a07f20d3c01513dd065600a8e94831700545fe417f802a07e20b7c01507b1056e00a8dce81fb00548ea40f7802a474a052c0151015028e00a9146813300542e2407b802a386a031c0151af1016e00a8dfa80ab00547884053802a39ca028c0151c4900e600a87e6806f00546ec4035802a365a010c015004100ce031801580a20054019805301e900ce01988531072147441e4033a37e00cc42188390a421454419883d22aa207a019c8390066214c23d852700b500ce09c803308f600e401a8037099220ec4258055107a0d5c214805b890220ca029c98d1ec100de2a78036809f2f345dc851d172900de04c898d0d7100ce42c803708f600cc01a804f0aaa014c5d0881e80ab016c40f4053806e014c23d804f006a15544aa8033103e186c90380a480a7013c01b847b006600d42aa8195103d00de42c805301ee028c03d8955007200dc01a805510522124425882d03da388c2de8b771076005c670886319c9028e1d280a281ef03f4418882d107204ec42640a999ba0c6468a40a5831e04e44188849109620a44168b771c5502660288055013101ee34683a100f5028e0fa89310b5502860d5855c81332534278407b85c63982038d2690cee1f1202dc033006a06ac17a401b80b6006c1d9812b223a3bea00dcefb223a126c31f8efb1baa1a3c30b91d9003601c42368ee1136217546ec81b90b1646b2038c64b0c7e3bec6ea8617235a1b5c21585fd08ee1424151887a80b7006c77d84251baa08a4347861723b2392c2748ef9090a028c031846d08de26c42ea80a5118a3e9c31f858a80373bec6ea82290d1e185c8ec8f131622023c24d84e9171d006677d8dd50452215c08384850c39001e1658da5001900160cb80052006213c27e400580f6400c30d800523f2482c00389770c9e0adc0e74007800e065c00291f90596388c36d80710c361a9c00c8f3700b6006c34e91070bb211ba00dcf3707e20fe45b489c90b7e128c8569081168e006a02dcf37035216fc4e48803135d006e2e080988033001c0cb80051c461b6c02791f905961a2c85180710036194c00c81a9030a060c2658ed31d05006e0038197000a47e416590a31c461b6c91a807120061a9c00c81a7035206140c18bc9003641b440184c880372724237879b1ec242b40b7815a803307047699081003241b40bc813103162f42003c197000a006c71140058c36001402d8fef1392065c0508f81075e0b2c75986db002e01c480186c31ec2001c0bf80a911b606bc2a3853b1a0502a61a882cb0fe6259c5ce4007832e400c4e48f6106a20ebc16586c3000e26dc4f187f312ce33b46748ceb192603dc20682a118d5016e002819701423e041d782cb1d661b6c00b807120063cdc0c2818d031626dc4f187f302f20e341a8896719da33a46758c6b17fe320a002c19701423acc36d8071015203340da86a7032e01c40508eb30db602a4002805b01ae400c34486d70cda174c0c78f81075e0b2c00b81c1029a2c8a0e0c3351a1214fc64d41b58142065c759801b8db62a1a002c197200601c40508eb30db602a48cd80d301ae)))) (q (q (ReplayFast.packedGroup 6 0x1245cd81f30e7a1df401f8be50ace158c078c40901d712a41eb40e98aca158c34a8221082216ca024c327177e00fc5f2830d002615942b1804917da1a5411084110b661f543b5834a80930ccc57181ad06660cb4571863f01d604140748bab009208a41938bbf020e2f8406280f117b60f147ad8100820f00fc5f284030062004c2118e2116da03040788bdb234a0f147ad843d089e2e2440a8af681d703a45d58327177e00fc5f2830d0026159c2b284ab09862f7c20183ed0f1e1da41478d8a81d303a4086810f020e018c5f080eb098612645ef8117017202fc58d824b15ed03ae0748ae304821bda074c33315c606b4199832d15c618fc07580e9022e04165ef8419138d03a61998ae3020a2f8406180b916da2c6c0c080e8820b02c411484231c421aac5b68105017602d457b8b1b0536410208bc049064e2efc57180f117b61724080cb1f0ded03c601f8be5080600c418680130ace15942b1802720b601343b387910f0a0fb41eb84d7051e0d22024c327177e0ccc1968ae30092086410e80eb17122eac0dc85c9053a2f6c08b80f10202049403182c903bd045e01f8be50026159c255810700c643ec5f0410184c2056c1e440e7844a0142045c4bf17be00c40098047080a4322042c0c301822f845d58225036901265718213044208645cd8bed17120cb41998146808f159c2b284ab097e2f7c20283ec807f00fc0238b6d15c6025c0878864807f00fc5df812b15c6083410e8213044208645d58b9b17da2e240da832d06661bdc06784250bca2f845ed8033165e12ec0688d75163603c457b8539094e2f7a023c6f7007e2efc095830d00262b8c2b4856505da011c39d81f317360ccc2ef84bb068e1d94395819f033614e406181b109d9011e01f82ed177e0c340098760807f04ac0098ae305e20c9c08786f7173624441a68305005e08545ed891b171242cc2759119004e083c29c81ab17c2233c5b640138ad21594023801316da047c08c8bbf167600fc18683270dee2e6c7a6808a807f004c5b681191676047c5df812117ca045c57180c680270594009403d82f6039a009c013008201242b38b55007a2efc091811b17ca2cec4968feb030212ac25f8b1b010e2f7a01ecb550026010401f803d022e15a42b3817115ee01a408081c91676047406e8be50dca1bf4841808517b6111447c855117c107260b88af7125a037c5ad818117b22c6c744834f17562e2412b8b7c820305c457b8069002601040238117060a022c5c487370e02020c12b91891755022e2b485630201004e02080470ad21594186801317ca04740918b3b177e059406f832706522d545cd81f30e7a389c045410185da0c140e4408b95c605c457b8069010a420c21e844517b62f8459a83068027022c59d830d008200fc01e85690ace05940b88b5515ee037403486e500261bf438d908302022f6c255891083fb01a40e9c17115ed073e0b28b54839307445c4408b8116060458d810f02e206ac57b8f6f1e8e06c62108be08117037c08b8ae301163f420d6c5df0ded061645f87eb118105de03480bf0b4505862d781cb1301054e30d85b8829f05dc0a98161029e277c36e8015000d05de0a9897314ae17a402a8573170e296c6d29173121d054e0a98177240a0c820bbc9df02c325cc52b82d702c2285424985730aea158c3508177121e296c1908377047610ec5a287bd072635c437c83650cf622dc09c91c5144905de50a8515147d058602a815396a629720a7c661142900165078055000a21ac50541458596003404acbaf11f9001604a8a15000a229204aca07012a14e430586c314221b840d685af10361f5c7d5920f13e102562f48a07142219dc32d85af012a0b443f287bb0af205144b081cb11f905161c082dd1105025650886770bd220d441b88fd057a0adc15f8161012a25841c082dd1b3e2c2493240958b5e196c33b860b039618d454485e313021ef4091840d1a9e499c2ca40918cba197c32d897e811b015400240778b5a3f0c1f38f1f079e0e4c19e8bd480e7125429982ba80bf16b42b2869f047223042f787e50fc61f8477783531a9e140436240558c063d8402a807723ea00546b4824480ab01dc00a814f071e180c0a981850122023444b912721ee0e1431c864102960ee402a913b17ae3da478388c31bfe00841f2807280ab015403b8153071e225c32083b9070a052c0c280911d26005487b83930cae18fc31c817703fa449c18f808d012a053c0e38b0100be05142a7846e828b2fe4263862f0bda47ec305902713021f846a790011bae2b4a02fcda30c8218e402f90570042403c02e80738796051202fc641003e074c02f405580ee054c1c788970c820ee41c2814b0c7243dc8938603030a02340488243029e1a940d88dcb1b4601cc02a8f7b1e2506c6783826b1b62230c6ff8fe706720fdc089418582a601dc0a7838f0d4a0dfc5d84153812a05dc305807703fa43dc1c9838f240a054c2c98dbb10321f0440d87d71c9e005431785ed224e2aec1e1814f006e187c44b86570c8218e41c28243030a02440b3826b1b96071c6d182ad08d216945fc85791e1629120c2c1770c1643dc1c992050b2636ec40d87d70bda0e3c5e58d690d4a2ec415a862908f22d0c4a9415380ee053c55d80370c3e0e3c44b8641070a43dc9028bcb0486180c35286ff08d6) (q (ReplayFast.packedGroup 6 0x85c5df8b89060a369a018c001167600b40098785004e0134106803f17ca04c43bd87870ace15940da8be100622c6c065891b009100c601f8be502621dfc380877b0f0e009c02e8bdf0062034413d8af680bb159c2b283ea808f02ec0b58af6807f1dec0158b6d007e2d540158b6d0efe1ebc3be87a10e52000459d80130b96170c31984a902d62bdc2a4844715e614ac29484e50f5229ca01fc71500022cec1738be880631e143c18001167600b400985650ac6105c48d820d009a02e40628b1b175630b45da807b04562fb45cd8bbf027a2e22015c77b004e00460008b3b005a15a42b3817102ca2bdc5aa806901ba1b92000c0130ace158c008800117b62fa406f8feb095600ac5ef8ff717ca102401883d70efa1e8429d84e08063037c008802b17be3fdc5f2800109522f6a015c02b002224b40c08b1b1fd612ac01e8b5500022f6c2b383ff010e02cc0e9402b97d200ac29f8b6c805700045ed802b17ca102400885670aca158c7f584ab00622f7c23f87890efa03aa018c0111fd62db401880c101862eac5f0841500cd00c60088feb098613145b6801315c615a42b186f705da03cc2f2856d17120bec5df82190e5e068a015c0111fd600045ed8565095612fc5f48bdf07fe11fc3bc87b5005643445aa402b80022f6c1ff856508fe1de40368b6d0026061c5608b1a80030044496803f175600045f080c50022004c0158031007a061c0c48b6d16362f644fd828d239a1fa2018cbe916aa00045f0802b17ca10342a0803117be011c0c08b1b0f2610f4856404796aa00c45ef800117c200ac5f28541081a00fc5d580c50022004c2ac8047031a2c6c035809b1fd61c3425587a31d35011e1e0841317b2056492b8795125500c60008be100562f942a0840d007e2eac06280130ace44542568787010e1e7c58d8e9b03021562015c03f175600045f080c500222b8c095802b16da037c7f586f71fee446c25d80c70bca2f7c5f48bbf171200c420085450aed00ae0008be10022159c2b2803d03022d5458d88d917be037c7fb4001807e2eac008841b00022f940158b6d1c4200f41068b55125a060c0c08bd916360a3405b806b013a1c343bc873f015e2e6c1148bed008e3faa015c02b0a7e2fa2015c03f175603040008be5025600440098ae30ad2158c06f8feb223612ec06386f7177e0bb42f2821d033a1cbc5c440018836004402e802b000224b2028c5670aca100c184402b80462bdc09280d3006500060008bed082200fc5d5821f00a22db4060810717be2fa42a1801308ca2c6c0158fc8800301445b6803f17560044571808900022e6c06a8bdf019e041c10e8217177e2e240dc8ae7161a06f2067cae30aca009442381011712165c00f80cf2211041e01880c10022004c2b385650dd21e1c1f684ab1fd50406012802317122e1457b40d58782118c2be80d4800308440004089807e2eac0288b6d018200440098ae30096100c5ef83c108c615f45f4854301aa2e6c04480ae81ab42fc0df824c815f15a42b280d480bb00fc5d5805116da030400985690aca016402e820d00da02bc5f686ab17362fa42a181a30e4e1cec06ac1f105120a2c5ec818d163502be10680c1002610440008b9b044e2efc074878b20f1000606080130ad215940008b1b031a2fa45ec8543051207c4044c7410345000601785690aca0a2c0f8873b0e7e1ba43868001013901b6008892c80a3106c0088e2101ae24b4008803d16aa0834093803f175615a42b2818303022f6458d80b7051a4164386873f0f1607c45cd8227164a2efc0748bec807f00442b4856500a2106c06c803f177e01b45b681271c42018c5da820d17da2e6c0448be501d21f3c39d81f3062a2f640c1892c81130224844406d802201b47f5408b88ca2c6a036c051007e2efc20d808917ca1524036408981b204ac0f78063176a08341158bed173602bc5c4403f846200fa036c0510836019e25580d9002604940ea806300662ed45df8bed041a08ac5cd8b89015e2f9402dc69508220f4c074405180a2016c03384ab16da2f845f2854d081a030c2ac81e080cf00447f5405b80a22db40448bbf17c20044095841d00ce2fb41198c2d00b62c6c0688af71fd6159c25584bf17be2ea438990a080cf04ac0618011002615a42b38221081e01b45c4822b00662cbc0688b1b15ee00ac0118f8b00ce022c37280db022901b61108011004a022c7f5405181122efc008806d17ca10740d3805101ce2fb4313822b17362e247f580af804a15942b18047011604f43c7406d81aa049c0448bbf17c2004c2b48565081a04045da803317360834119822b005e2fb45c480e9004a1f3c3ea87b9009a1cec48a80b903e22bdc58d828500da060405741018ace107c2098bed17be03a43e78787222a2fa2044c0111ce101261f58bde807f106c06c880680171cd47138563180e42b457b843d00150046008804917360c342b485650ac6037c37b8f8505da2e241078f4e802300fc5f28bbf061a15a42b280491736084c0f987450faa03a45f6873b0e4e1cf4713812502022f6c20f808916da05940b88b5515ee008c0088233045e2eac7478b8880230c342b4856500922e6c10981f30e8600bc01f8be500663884058801117c102260098549011206945d580b10466016a082c41f163e033c11785812189040618685690aca) (ReplayFast.packedGroup 6 0x3372008c55b00262c5c6948ca91a56004c63b8119004a0114693880903660024644816b18762bcc05d872906020784713843d088e104400880831a4234b483e8b1d0b75004e009802b003a21e44ca801d0026156a017c4651a45007600e812b005e00ac009826d141100be0098ca91a5614fc54380130aba00bc694812b00564462011c0c30046349a017c01309a6156c4f1402b802632a4695853f150e00ac009855c8057004c2ad80131952008c29c8bf3012e04ac25f8d230956043c015812b002632a45f9811f018e3452011c0c1017602d46798c3b18b61204011402b802632a4695819d0e4e1cb471987b30a6a13ec6448189030e347c62d83e9013e10141468d2d00c633ca012c0c3081a078200ec013003a32a2009c1651912004c69480251a4e1034695854102e230ec22280bf1c524292012c02b03f200bc6448d2b09f6004c694853b004a144c015810f030626ec68f921315860e5c1cd89e715c22542017c02b02f607e2015c02b005b0594644402b804a04e42898b651a55009e0b88c3a804b45340c1818118b624640098d291a5621e47f584ef1a3e14ec0d58171035230ec1548f47050a349c071843d088e27946904013802606ac69580251232322427d82671fa1009600981ab1a56004c29c85511a4e12ac25f8d23004a059c644851316c100968b38c3a80270094015801302160a7a009c02b0842388406b8027007a322401284c1097e049c69581110302060c909851309f6004c68f8d231a2a00b40d38bb51fce34b466e83150b1e26f2016c07502be07dc01b402b804e00f46448025097e348c2558d2b1a4e1004015818118b61d543db90d2805724b4013c025021e34ac455853d053e349a012c12701be044c0c08c5b163234840b8909b1875004e116801280473cdc5f9826304e615ba00ec53f1a55004e666822719ba06dc01782351a5a018401c800d004a05940b88c89187616ec0348e8b0e021bf439b87df221e1d3c1768d210ae61bdc63b80dd0dca0eec1f040118806102469183c11a41002e0058a070a4e2b22005c51b0a3e2aba000c0010262012c015400197ca00040058af680030134015802717b6000459d8c0702e205ac5ef8b6d16aa100c09b803e801700ac0138bdb0102002c5c48011045a00c2008c08100162e24019802717b6000459d8ae30ad215945df801d00222fb47ad8581003e0f141e082ff03c62b9c5ef84dd020a100c01f8b0d0f1e2e6c3a1893280230134011801300b603a42a487cf00222db200ec023004e2f6c0008b3b005a15a42b3801d01b603847ad8b5517da01a437580e8806700ac0138bdb15c608340188bbf044208741098bed17562e6c7ad801d0b9100c60978f8501c242c40bc400b804e2f6c015841b0016085c10c8bab177e03640ea400b801615240188b6c8017013401580011676004c0058bed0822016c5df80330e5a1e9474d8bf10aaa2db45798be88067008c0138bdb0056106c0008b3b005a004c6fa8311016207545d5400b804600ac0138bdb00022cec01685690ace15940058bbf00662db406b812d02ca2c945aa8b9b01ba01a48e0843280670134011802b004e2f6c0008b3b005a004c57180bb00a222745ef830d063203545cd400b809a008c0138bdb0056106c0008b3b005a004c09781330316018c5b680b1175601440ce8bdf00161ca2018c1cf009a008c0008b3b005a15a42b380dd00d243f2011c02717b600ac0128b8900462bdc0188be501a6113c2b288470836000459d8c0703b62cd479d8bdf006a13345f684b1177e1a54438403181a6106c09881db006500ae0238af717c200c45b680c3004e2f6c0158be5083a000459d8013088a2b4418084ab1879011e0b5803116da000459d8b5517c2030c00985c70b9a011c390854b15a2419439387b317d213ec29b8fc50285011e394803116da000459d8be101861ec2018c02717b600ac5f2841d17c204d40b28b5502e22bdc0118069008e2c6c06480310065011e0008b3b01ba011a018c5670ad2000459d816516aa03740b88af7004600b403486e70e7a2f8405f802717b600ac5f2841d0026016410686f10062103c5f6402b80562db40008b3b009203740e7404980562db4026804902ca07f45aa404d80022cec2578be88093000459d802d0ad2159c40487170dce008c0e940478172000459d802d0ad2159c217402b97c206642698559005500fe2b3856509620fb2015c54d018610340008b3b02062fa2013c02717ca158c2b3802b01e1009e01585670ac604c40138bed08160f540258046804f04c401580270ace158c212803f07aa0f5c0248be100c62eac0268bbf00ba44145b6405d80022cec016801301821484542404d80922f842b38563005600fc1ea8131032a034c2238af680971d2c5f840498ac6159c015803f08820f52023c44117c100fe025840707fe2f845ef808b0262018c5d5842500022cec01f818b13d62efc1278b9a807f15a42b280d315ee16645cd828b0e2207c2015c7830ef61d0c719802b07fa012c204840708162f945f08bed006203340698b1b212a2bda018c001167615a42b28131031627ac5df8933173500ae0158b6d0ef61c540008b3b007e2f9409880310182030c042804717562f845cd8b5503ca04a45df4031804e1e1401f8be500022cec0168013009a08340188bab043a))) (q (q (ReplayFast.packedGroup 6 0x3e00e803504ee0c844d389a9008a00d419089a70c1601044ce89a9003a1a7c13b895b0072268c6b4899f1cb212540078818808b01541c090f505ba270443083930fa2268a020c01d008200dc5544041801600e400e86a500aa0e1c0a581ab02f21bdc0c78f370c02445c2ee846b1f6d00e6435801d80161a9401a80410bf6401c1ba80450cfe01544bc85ef008e007440c87c10642054401c80ef237a29e44ae40398d4a00d402085fb200e0dd4022867f00aa25e42f78047003a20643e0832102a2273c7b081bb00721fe200ec32102a249a4800839303422e4c190869f04ee187c0be89d7003a06bc46e8533139d011e020804714f2256a023c0350082401c1ba80450cfe01544c889790642491c82781ab03420e4c3fb40458642276c4d48a530c1649c40244041806a0c8402089db1352291452983970ce2158c305881b102e1dbc0228047009301544854047891e1ff44df84270a0e04e48084045806a0c8402089db14a626a43388819148a158c16c869f04ee38dc333820a8083002c01a867f008e17a4190869f04ee01544bc8049008a01048c684df087212e2024c0350415011e4ea86bb1345010627e803504ee0c8402281af231a010424584b907260b02022c4fd006a0c845c381a124bd01060d7861f02fa122a01fc6dd006a1b8a01ec239047a23da01cc9db09ae273201bc14b001500d636d81970015007630b84350bc2395c00e83f503b100ce24882ba80631d24727856304760ddc6aa86351cd6097c310843f0ff900be01789491abe24ec0188943128a2e1c3fd8677001624dc32e886b0c9e00644a085ad1d5201da018c937170e401c4a282df1dc625048d4886b125e0b5c1c68924805f1b6c711402d927214cc111800a8047008c6eb8941005a14e4298808f127100b6005893d004600b449c8533044500b66eb80191281008e781894480232a7c50b852f1449002e005801100462292008c00b1146229402a8887002217ec01788ab0eba21ac53c88b71166226c44788b1248e3924052802c805f002c451852111490046452800b1146004429088aa8023002c45188a5002222dc17c802d8a3622a2008c8ad0022229c340800b114622944598371250a22c2008c00b1abe0912005c0112446002a008c8a5115200b4008400b9162226c01688ab114a002c45b860b005e229c34085310a4637bc45a88190c021e746b983e70d7e0dd434084910d4601547b08887111e49c40f6866b05ae225444486851a9222ba017c02d1156229489885151151004628a88aa801700b4452800b24722294016800b113618047b0888f182644c445484930d4610ac85188b300220e74457400b805e015401788ab114e005c44d860109aa12443518f61111e0b5c459867b02760e742bd8895115e22b43468615151e169c1d5800b0596300c5d9402f9156148c45a402d805a22dc45288b30062225409d802f113500c624080e5234e10ac5fb8454805f00b445b88b10902039430d86a7005e0dc400b91e7006237ac12481670ae21172018d1e702a622c48d382cb18062ba46848fdd16c23212017c48101ca469c21583f11dd6024a016c8a5005e22d40168b38805f2c5445288b30cba3a7436d88b7005a00bc454849311663a7436d88b70d3e22c480383750c0221ac02a8f611136221c44782d7047617bc77188af05763bbc57287710a0a0d92017c8b30c0200b445486c3114a229c1b8802f0cda22c43058aef0d22169c2d683e70b0a22bc43580551ec20acc474402f86e200b43618b43116622b474088b0805b00b4015c02b162900b636188b12262229c34088b306e21b7401588ad156a0f347ee84811d0a059c22e402ba26210d435485fd1fba3ae46fe89b50902116424e806f01da0f6c285816f21c6091c82040278a3a138a012ca2f161228a2011c8b50a4e228a00fc2cb00c9000e1c88f390005007603e80aa8027024428140119df6375411483f900361324197861708ee0a9c101868f1b66015c830400f8f760a02005c6a316c500268a480528007000c016801318ee03740088009001e3482004c0091a4e002c001801318ee00746948b17101100762a88b18801f000c0b88c3b00d200440098c7701ba007437e871f001d007622380091a4e004c63b908321ae010405e8c5b01f233cc00e8d290e0a00ba00ec0091a4e000c0098c770842079407380a880231c5c390801318ee03740018171187601a4007c14109f634aa004c01318ee002464480dd000634ac27d817102ee30ea005c00302ca32240058d210956004c63b81711876111c695806901ba13ec81f400b8956000c0098c770016059464480dd001e14e42a88d271a56004425e8d2321a61ed43db87790e321e6485080fb077601047f0843d21090046001800b02ca322420e800f1a5613ec0098c770aa2349c06e884102e210f461d8069017e1582007c8f90017000c01380131a5634a4255800318ee05942268c8880130594001cca91a5614fc5438011000612ac695801318ee12cc3248d228007004c63b8ca90232008c0ce87291c4e1c9c38a80110262427c44e901b1912036c0018009001e05ac2ae8c3b210610841808d21087a3f8407a8b35093a0bb4278843d215a348c8fe8d7b0ae63f8400f87290e6a1cac00984d10d1e002c00e8f6b03a234b48608ccc803b0c3410681eb040e) (ReplayFast.packedGroup 6 0x25740b088f6805f007401284f7005e00c41058481008900c6017801910c2004c32b801d004a002c0d58481007100be0178a53003a009400c8677141e124c521896d056212042db402f803a009427b8019121625e447e802f1211004e01e80010d7a007435c86030bce3864012801900260dd40168173006200e628d8038806327c44b089cd141e282c01888fc807b0004737403993f227fc4af89fd008e23ea01ac1730ab500c616b8669039600c417b402d829e2922012c00b004a00ae000838702961fd2012c001124206ec01281ab00aa006400089d105ae28a4480823b06ee28b474289f5140e00c42f9877313c20d8431e8364804b00041d8401d8002248200cc0011d39003e1658bc100190026053807e8003003c0048025005600e401a8019200e0154430803d003a00bc0058677002606ec0d580471452275416b837700021bb43b888190059011e33b860b0b5e10ec3dd8e4f0fca1b2a017c90511ce240447b925d1dee4934470802f001500f600c9007001200940158055006a003c4858a45007a00744ed403d945e25bc3058377111639640058a21005a1dcc0bf87490da2251200cc01900920e1c01a801906ea00e40158025001e015432e867711ce240447b82d709260f7c00588e1005e0aec0848906805f14cc0bf88fe80330dd400480350c1600e40158025001e17bc017800b037619ac0238677070e2744025803d125e14cc15b89cf003203bc4eb8fbb030a0bbc02f404b8a3646344e54047870e276a01ec035001249a440d802f04a6182c01c8025070e25744978ef7007a0adc02589d4805f002c0238775103a1dc43e087730fae009400485ef006a182c01c802b001e06ec0d5866b005e28bc33b90010c863c2c2d385ad1ece28aa017c02503760b5c01c866b008e1dd440e87710ee608ec00480350c16003c2498e59009a05fc028924d005d01463a4825306ea251460286d100962912026c69f14424934777893902122872023c025047600242f78375006a182c01c802b001e14e400581bb035600b416b8fa9009a206c40c83990fae1e743e0804700a224e44a28b79104e20943408533068a0c6c57784d700961bb420285b1029207a47638b7480a30dd411d8025001606ec16b83651f5206ac31e404790320b5c34f8a170c8605b40848a2a805b08ec0dd81ab05ae3ea4026836507260e645d18139032602b40164035807200ac0128009001e00d452d8973130a28cc3508493029e2924803837500aa243c43589df05ae08ec0058047144a19ec26b839d14a204241658da51292183402587730df60d9427d8bb6808f003c012802b007200d4519814f1492401c0238a0300aa296c4c2837510d6277c4b982d7121e002c0d584930d4201343b88eef1dc62942026c23b05ae3ea41b283932371012e2f783750e921f5c0ee825c808f00d401c802b0a3628ca01cc02b000a273401a800f001200940158039008b281c4f88a15142225842f684290cbe0b5c02a88fd06ee002c19b893702fe28140848073141900e64e68035001201540128a151422258447e924700160e640ab402b9abe00e401a820522aa00aa01ccd5f093a10f401c8fe107c60f74803841b0ab205a48df4039887a028c6b480550012003c01a91e51aba00e41658251076e0a9459081ff230217042da8b8719f234bc15b8a9d012900e66ae864523ca003c1728055004a02940fd91490bf6079c8a68338804b002c028802500120114007800b00720b6c02a860b0d3e3d841c68a79235e273447e8a11140e179c7868a0b13e208ec33b88830ac610a42e74025808a002c02a8009001e013402980471ec2179c2eb85d114f20e3430580390cee197401281090556170458f833d1f760ad44ab40258cee3d842f38a79071a0b6c5bc804b13a20094926404b94f22de47b085e7235e012c1cc826880a70144005404d80160134028cf61029a1d4a026c00f0726011416d80550012011c33b9001009a24042f7838d14f20092026cf610bce012e800867705b60e3453c91af1612146c4fc4047945e46bc7cb4045806a01146af8a33142a46bc3304045806a296c0048a250cf629e48d78205142a10e45244039873e43d2004c00b008a29e45218563235e27f47b085e70bae17441c68055007200d452b8a530cee003c35281ab00960ea402382ab143e3ee4004404b80aa24244a182710fb210a48f28a2c808f290c16d8a530cee04241d48a4b0b820aac40991490c1e028c516404580aa242401c89d9006a295c5298677001e25b416b83770cbe3cfc4a18041145a002c0bf8a1f00e604245254041a3ca002a01cc00f003b379c005400f806a0c8413b801d0082003c01c8a53008a03cc1c08aa921ea445c1c989fd0272287c6b4814b145a1b1c21487ab1e0501164358a430cb6158c4b682d500160e1c6b4814b1aca0dbc5168005072648643034039803a21ac0228351001e010400e80350642012c40c8047148a04fc4b48a1b00721a7c2998495179e2a32025c0350642003c00e82771b7a376c1c98b871432002a023c045001e010400e8035064209dc6b488190f82205c34f8047226609e2023c96f144228bc24a8afe808b010400e803504ee0c84079805507022aa487a82dd1382445c4308139072636f40228b0913fe288407f8d69145d011609c8a1b13f203fc01ccd691451)) (q (ReplayFast.packedGroup 6 0x3c1400c40018002000e020806f002e005400980071466000c3708abf120209f444f800a800701bc00a8a330c16005c00385eb145e237400682ed06f20dcc6e080030fda24ec407800b072608fc3e587d71c120072006c015145e004c003800d101e19bc0318abf0ea1003600a8a0700de23744b282db146628bc33b80070cb2005c3e587d7003624040078f230016003440687c1244a007612c8a2a803700545178013000e17ac04c838914522ab43ed82d104fe190a00cc02b001d005e00a804113a10056009800b002a120400e401589ee018a009c04100b9001e0058029007a007c0168015004a005c00980070a62169c0384017805a007c00a8025007a19dc00b88190f82385412a85a71df6010a00bc2c3004601b42894015805a007c01e860b0056006480080270726004c0058017002a200400d87cb00860964027800100c10066016803d10321f0400c801700250066016801f23e2001a00bc01f0cba19dc015801509a6006c0298696802b35f40054007805a00f400c8007002a146c00b40279cb2005a00cc02d003e2bbc00bc0410045001e00f803d005616bc2d68051008617f400b8a87000e0004027861903822a8c00540078056006455f8006802f007c2d680430b5e014401684d7092212ac32e86770d3e00ac29c85311bde13ac40c881718321e743e08e3700d61454169804b0046001c7b38099246e012401a806500f200fa00ac805009a14744f84001806e00e40008015002e0e0c0334017802e0e0c0008adb00d1005e1c18adb002d00061218027002a000402380fd008a146c0174001800200ec018865f0c1600cc0058e1103560e4c01586230d35014e2d680428077015401e4033802a03f402b4031806a09e400a838315b6016a00bc015002e196432f8032802f090c00b8027a2b2002a00bc001002a27d400b860b002a00ec2d385ad004e27c402c80310bfe014c77e83930d36135c77d89f280a7190432382e31d4d00ee54183931c22002a00bc055002a280a006c0050005001e027800700063c140054007801600b402786d3007a182c0bf81090026014c02180070d8a20643e091d7003d001e29980231ef20534287849f03ad00160028007007600340158016801b00ac165800d01ee051428e89e0802f0b2c00b800c8077001c002800b074600ec4e98523139900ee00591e5000a001c00583a3231a064200ec02b0141001e002800b003a0e8c01f400580de00ec0058007000a0ea41ad805e8077001c00591e5004600ec026851b005900ee8c6801d8056013a003c06f0726002c003801d0c1600ec039807711d901ce1d4809500e6148c5b7407387520254015898f0a3a003a00ec39318020ea44878a15250226b2003c06f003a243c037801d072600ac0068007052e0a6450a86631f8214740fa82d31466071c0e280a2803b182c1c9803b0bd60d6c005807b11da0ea400e807d0a4e1474039407d8c1600ec2f5836b11c100761ad801d06d6238a03dc60b0076002c03bc8fd0c1600ec1ad86630a3a149c0aa807391f645543a8406f8052002a000c00123ca303a010c2e90041012e02585231335004632380108073283c00591e5155600e2036c00b029a008a030c061007d01ae33b869f09223b748bc83130fdd016e02d851f0a4a261a034c5270d91019e4ff851f15b628ba01bc0371afd01560ba800a809f01540e640018002013a014c00100510196000816280c7000417e4061800238ea02fc001050d017600084b680b7000413a405980021b5202bc00114c101560008e7880a7000455c40518002291a026c0011401012e00089aa809300044a3404780022a42022c0011595010e0008a4e807f00044ee403d8002297201cc00114a900d60008970806700044be403180022a2a017c001156500b60008a1280430bac010402b800200fa012c0011479008e0008a30803f000452c401d80022cda001c0010005006600083d080270004511400580021b7c00f400180022a1c0098041000a259428a89608027004c8d785150a2e27c2009d1af0082281c29089f48023010c2ce4005800a002c8f28a2f0002070a002c005011a002a002c041000a008c00889d10a2a2732008c02300aa010400889010a2a23f2008c0230002004428a86e1141e1f0c74e8a0a80230b5c00c802300260074020800b0cbe281c0848a2b004a00440198a16804b002c00e817f0025008e0008a868027001402a80190cee0004009890313a6214449e40138026007400280190cee0104011802513a2086c4974023a44e008a012c013003200140208643058609c2009c00500aa205c3b780130002240c4e982a91f51004e0028019008200ac009864313a1004e015801900aa145401282d7073223841bb805511c21844009893e8057205c3b7800500aa01040168515139a1dbc02a802a805b114c4e8402b9f5223f2012c0051399007600280410002247446e85150415001600c80410016197c1768001070e379c0028a8706de125c28a893b00ea2e543df40198002010451982ed0dc23a74016401791ee0adc49740138d5e000600980011656005c00982f90d9e27f400bc0170026000401a8456802f004c0008017077e09ba009c001002615740d5800a8027004c015800a8027015400e8025003200b401789d9005e004c32b8479003a006430589d513b6) (ReplayFast.packedGroup 2 0x72004c00192230006000400580050296015400a8013000e17ac51989010c1600344cf868306fa25943328d5b1b6a203c03a8e4f00122a8c0ae864100421ffc514898b0c6a28ac2d386190021001600291ea801b000c00a80010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26375 : (runProg 6 (evenMask 217) (s26375,get4 s26375 0) p26375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h74 h78 h96 h103 h106 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s26375 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R (R Z5596 u32 32) u96 96),Z961,Z961⟩,⟨(R u4 Z1825 4),Z6622,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2787 117)⟩,⟨⟨Z228,(R Z4696 u120 120),Z228,Z228⟩,⟨Z1127,Z5691,Z1127,Z1127⟩,⟨(R u103 Z2058 103),(R Z7319 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z519 u15 15),(R (R Z5119 u32 32) u96 96),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u74 Z1326 74),Z6006,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2306,(R Z7672 u64 64),Z2306,Z2306⟩,Z3375⟩,⟨⟨Z736,(R (R Z5378 u106 106) u120 120),Z736,Z736⟩,⟨Z1533,(R Z6345 u64 64),Z1533,Z1533⟩,Z2602,Z3637⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4089 u15 15),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u4 Z990 4),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z6753,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2866⟩,⟨⟨Z315,(R Z4972 u15 15),Z315,Z315⟩,⟨Z1164,(R Z5769 u106 106),Z1164,Z1164⟩,⟨(R Z2131 u106 106),(R Z7433 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z564 4),Z5182,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1367,Z6074,Z1367,Z1367⟩,⟨(R u46 Z2359 46),(R Z7747 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3443⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5436 u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1592,Z6426,Z1592,Z1592⟩,Z2662,Z3726⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4443 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R (R Z5638 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u46 Z1935 46),Z6861,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z351 4),(R (R Z5013 u15 15) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1203 u32 32),Z5821,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2225,(R Z7500 u64 64),Z2225,Z2225⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5242 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1403,Z6206,Z1403,Z1403⟩,⟨Z2459,(R (R Z7847 u64 64) u111 111),Z2459,Z2459⟩,Z3503⟩,⟨⟨(R u65 Z851 65),Z5494,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z6497,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2721 53),Z3778⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4488,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1103,(R Z5664 u106 106),Z1103,Z1103⟩,⟨(R u103 Z2007 103),Z7196,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z5060 u32 32) u96 96),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1271 121),(R (R Z5869 u120 120) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2264,Z7616,Z2264,Z2264⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨Z641,(R (R (R Z5342 u32 32) u96 96) u106 106),Z641,Z641⟩,⟨Z1469,(R Z6282 u111 111),Z1469,Z1469⟩,(R Z2506 u110 110),Z3581⟩,⟨⟨(R Z913 u66 66),Z5530,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R (R Z1762 u66 66) u106 106),Z6545,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u117 Z2748 117),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z968,(R (R (R Z5610 u32 32) u96 96) u106 106),Z968,Z968⟩,⟨(R u4 Z1833 4),(R Z6642 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2807 53)⟩,⟨⟨(R Z253 u14 14),(R (R (R Z4924 u15 15) u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1134,(R Z5699 u124 124),Z1134,Z1134⟩,⟨Z2067,(R Z7361 u64 64),Z2067,Z2067⟩,(R u121 Z3036 121)⟩,⟨⟨Z531,(R (R (R Z5123 u32 32) u96 96) u120 120),Z531,Z531⟩,⟨(R u74 Z1331 74),(R Z6026 u64 64),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2321,(R Z7679 u111 111),Z2321,Z2321⟩,Z3382⟩,⟨⟨Z743,Z5403,Z743,Z743⟩,⟨(R u78 Z1543 78),Z6361,(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2610,Z3644⟩⟩,⟨⟨⟨Z88,(R (R Z4204 u32 32) u96 96),Z88,Z88⟩,⟨(R u68 Z1006 68),(R (R Z5626 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z6787,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u103 Z322 103),(R (R (R Z4983 u15 15) u32 32) u96 96),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1176,(R (R Z5776 u106 106) u124 124),Z1176,Z1176⟩,⟨(R u46 Z2147 46),(R Z7452 u64 64),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z5209 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1377,Z6094,Z1377,Z1377⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z7762 u64 64),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3470⟩,⟨⟨(R u78 Z786 78),(R (R (R Z5440 u32 32) u96 96) u124 124),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1596,(R Z6446 u64 64),Z1596,Z1596⟩,Z2667,Z3733⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4452 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R (R Z5642 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,(R Z6883 u64 64),Z1951,Z1951⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z365 68),(R Z5023 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1229 u96 96),Z5830,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2237 u111 111),Z7520,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z627 78),(R (R Z5246 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1418,Z6226,Z1418,Z1418⟩,(R u46 Z2467 46),Z3531⟩,⟨⟨Z879,(R Z5504 u120 120),Z879,Z879⟩,⟨(R u65 Z1703 65),Z6510,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2729 53),Z3787⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4560 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1113,(R (R Z5668 u106 106) u120 120),Z1113,Z1113⟩,⟨(R u103 Z2016 103),Z7220,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z427 65),(R Z5078 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z5966,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2275,Z7637,Z2275,Z2275⟩,Z3323⟩,⟨⟨(R u78 Z681 78),(R (R Z5346 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1487,Z6302,Z1487,Z1487⟩,(R u57 (R u53 Z2525 53) 57),Z3586⟩,⟨⟨Z917,Z5564,Z917,Z917⟩,⟨(R Z1787 u39 39),(R Z6557 u111 111),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u53 Z2754 53),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z6666,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u78 Z268 78),(R (R Z4948 u15 15) u120 120),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1151,(R Z5705 u124 124),Z1151,Z1151⟩,⟨(R u57 Z2086 57),(R Z7410 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3040 121)⟩,⟨⟨Z540,Z5136,Z540,Z540⟩,⟨Z1343,Z6042,Z1343,Z1343⟩,⟨(R Z2346 u110 110),(R (R Z7686 u64 64) u111 111),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3388⟩,⟨⟨(R Z754 u111 111),(R (R Z5418 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1548 u96 96),Z6378,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2634,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4372 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5630 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),Z6821,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2922 57)⟩,⟨⟨Z334,(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),Z334,Z334⟩,⟨Z1180,(R (R (R Z5783 u106 106) u120 120) u124 124),Z1180,Z1180⟩,⟨Z2198,(R Z7476 u111 111),Z2198,Z2198⟩,(R Z3180 u64 64)⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z5228,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1386,Z6174,Z1386,Z1386⟩,⟨Z2407,Z7801,Z2407,Z2407⟩,Z3475⟩,⟨⟨(R u78 Z797 78),Z5452,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1600 u96 96),Z6470,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2684,Z3746⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4463 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1070,(R (R Z5646 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1966,Z6971,Z1966,Z1966⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z5032 u15 15) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5843 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2241 u111 111),Z7567,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u78 Z632 78),Z5285,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6242,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2498,Z3543⟩,⟨⟨Z888,(R (R Z5513 u32 32) u96 96),Z888,Z888⟩,⟨Z1729,(R Z6522 u111 111),Z1729,Z1729⟩,(R u117 Z2737 117),Z3795⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4609 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1117,(R Z5677 u124 124),Z1117,Z1117⟩,⟨(R u103 Z2026 103),Z7240,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 (R u74 Z472 74) 78),Z5093,(R u78 (R u74 Z472 74) 78),(R u78 (R u74 Z472 74) 78)⟩,⟨Z1299,Z5981,Z1299,Z1299⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7642 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3351⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z5350 u32 32) u96 96),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1498,Z6318,Z1498,Z1498⟩,(R u121 (R u117 Z2551 117) 121),Z3593⟩,⟨⟨Z940,(R (R (R Z5588 u32 32) u96 96) u106 106),Z940,Z940⟩,⟨(R u103 Z1796 103),(R Z6565 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u53 Z2758 53),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R (R Z5618 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),(R Z6685 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2845 117)⟩,⟨⟨Z281,(R Z4960 u15 15),Z281,Z281⟩,⟨Z1160,(R Z5762 u106 106),Z1160,Z1160⟩,⟨(R u121 Z2123 121),Z7428,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z551 4),Z5165,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1349,Z6058,Z1349,Z1349⟩,⟨(R u46 Z2351 46),(R Z7711 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3425⟩,⟨⟨Z758,(R (R Z5431 u32 32) u96 96),Z758,Z758⟩,⟨Z1568,Z6406,Z1568,Z1568⟩,Z2649,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),(R Z6828 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z4992 u15 15) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1189,Z5809,Z1189,Z1189⟩,⟨Z2217,(R Z7482 u64 64),Z2217,Z2217⟩,(R Z3205 u110 110)⟩,⟨⟨Z599,(R (R Z5238 u32 32) u96 96),Z599,Z599⟩,⟨Z1391,Z6190,Z1391,Z1391⟩,⟨Z2454,(R Z7832 u64 64),Z2454,Z2454⟩,Z3495⟩,⟨⟨(R u65 Z840 65),(R Z5478 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1604 u96 96),(R Z6482 u111 111),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R Z2715 u120 120),Z3756⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4468 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1090,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1090,Z1090⟩,⟨(R Z1974 u110 110),(R Z6981 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z379 68),(R Z5042 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),(R Z5860 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,(R Z7587 u64 64),Z2248,Z2248⟩,(R Z3263 u111 111)⟩,⟨⟨Z637,Z5305,Z637,Z637⟩,⟨(R (R Z1446 u96 96) u124 124),Z6258,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R (R Z2502 u110 110) u111 111),Z3568⟩,⟨⟨Z901,(R (R (R Z5517 u32 32) u96 96) u120 120),Z901,Z901⟩,⟨Z1744,Z6533,Z1744,Z1744⟩,(R u117 Z2742 117),Z3803⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4668,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1123,(R Z5683 u120 120),Z1123,Z1123⟩,⟨Z2030,Z7285,Z2030,Z2030⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z514 u15 15),(R Z5105 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1316,Z5990,Z1316,Z1316⟩,⟨(R u46 Z2297 46),Z7658,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3357⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5356,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1507,Z6330,Z1507,Z1507⟩,Z2582,Z3620⟩,⟨⟨Z948,(R (R Z5592 u32 32) u96 96),Z948,Z948⟩,⟨(R u103 Z1808 103),Z6602,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u53 Z2762 53),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z964,(R (R Z5597 u32 32) u96 96),Z964,Z964⟩,⟨(R u4 Z1827 4),(R Z6626 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2788 117)⟩,⟨⟨(R Z249 u14 14),(R Z4700 u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1128,Z5693,Z1128,Z1128⟩,⟨(R u103 Z2060 103),Z7332,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u57 Z3012 57)⟩,⟨⟨Z523,(R (R Z5120 u32 32) u96 96),Z523,Z523⟩,⟨Z1327,Z6010,Z1327,Z1327⟩,⟨Z2308,(R Z7675 u111 111),Z2308,Z2308⟩,Z3376⟩,⟨⟨Z737,(R (R Z5379 u106 106) u124 124),Z737,Z737⟩,⟨(R u78 Z1534 78),(R Z6346 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2607,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4091 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z5623 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),(R Z6778 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2878⟩,⟨⟨(R u103 Z316 103),(R (R (R Z4979 u15 15) u32 32) u96 96),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1167,(R Z5772 u106 106),Z1167,Z1167⟩,⟨(R u46 Z2137 46),Z7442,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z566 4),(R Z5183 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1370,Z6078,Z1370,Z1370⟩,⟨(R u46 Z2360 46),(R Z7753 u64 64),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3445⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5437 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1593,Z6430,Z1593,Z1593⟩,Z2663,Z3727⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4444 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,(R Z6862 u64 64),Z1937,Z1937⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z352 4),(R (R Z5014 u15 15) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1207 u32 32),Z5822,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2230,Z7501,Z2230,Z2230⟩,Z3211⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z5243 u32 32) u96 96) u120 120),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1404,Z6210,Z1404,Z1404⟩,⟨Z2461,(R Z7848 u64 64),Z2461,Z2461⟩,Z3505⟩,⟨⟨(R u65 Z854 65),(R Z5496 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z6498,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2722 53),Z3780⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z4496,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1105,(R Z5665 u106 106),Z1105,Z1105⟩,⟨(R u103 Z2009 103),Z7200,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5063 u106 106),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1274 121),Z5914,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2267,(R Z7626 u64 64),Z2267,Z2267⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z651,(R (R Z5343 u32 32) u96 96),Z651,Z651⟩,⟨Z1471,Z6286,Z1471,Z1471⟩,(R u57 (R u53 Z2512 53) 57),Z3582⟩,⟨⟨(R Z914 u66 66),(R Z5542 u106 106),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6546,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u117 Z2751 117),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R (R (R Z5611 u32 32) u96 96) u106 106),Z969,Z969⟩,⟨(R u4 Z1834 4),Z6646,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2808 53)⟩,⟨⟨(R Z254 u14 14),(R (R Z4927 u15 15) u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1135,Z5700,Z1135,Z1135⟩,⟨Z2071,(R Z7387 u64 64),Z2071,Z2071⟩,(R u121 Z3037 121)⟩,⟨⟨Z532,(R (R (R Z5124 u32 32) u96 96) u124 124),Z532,Z532⟩,⟨Z1336,(R Z6028 u64 64),Z1336,Z1336⟩,⟨(R (R Z2342 u110 110) u111 111),Z7680,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3384⟩,⟨⟨Z745,(R Z5405 u124 124),Z745,Z745⟩,⟨Z1544,Z6366,Z1544,Z1544⟩,Z2611,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4264 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5627 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6791,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u103 Z323 103),(R (R (R Z4984 u15 15) u32 32) u96 96),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1177,(R (R Z5779 u106 106) u120 120),Z1177,Z1177⟩,⟨Z2189,(R Z7465 u111 111),Z2189,Z2189⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z581 68),Z5215,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1379,(R Z6098 u64 64),Z1379,Z1379⟩,⟨(R u46 (R Z2374 u14 14) 46),(R (R Z7767 u64 64) u111 111),(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,Z3471⟩,⟨⟨(R u78 Z788 78),(R (R Z5441 u32 32) u96 96),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1597,Z6453,Z1597,Z1597⟩,Z2668,Z3735⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z6934,Z1954,Z1954⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z5025 u15 15) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5835 u124 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2238 u111 111),(R Z7521 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3237⟩,⟨⟨(R u78 Z628 78),Z5256,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1419 u32 32),(R Z6230 u64 64),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u46 Z2469 46),Z3534⟩,⟨⟨Z882,(R (R Z5509 u32 32) u96 96),Z882,Z882⟩,⟨Z1706,Z6513,Z1706,Z1706⟩,(R u53 Z2731 53),Z3789⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4584 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1114,(R (R Z5669 u106 106) u124 124),Z1114,Z1114⟩,⟨(R u103 Z2022 103),Z7227,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z428 65),Z5088,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5970,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2289 u106 106) u124 124),Z7638,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3325⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z5347 u32 32) u96 96),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1495,Z6306,Z1495,Z1495⟩,(R u121 (R u117 Z2538 117) 121),Z3587⟩,⟨⟨Z926,Z5571,Z926,Z926⟩,⟨(R Z1788 u39 39),(R Z6558 u111 111),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u53 Z2755 53),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),(R Z6670 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u78 Z269 78),(R Z4952 u15 15),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1153,(R Z5753 u106 106),Z1153,Z1153⟩,⟨(R u57 Z2089 57),Z7423,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3041 121)⟩,⟨⟨Z541,(R Z5149 u106 106),Z541,Z541⟩,⟨Z1344,Z6046,Z1344,Z1344⟩,⟨(R Z2347 u111 111),(R Z7687 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3390⟩,⟨⟨(R Z755 u111 111),Z5423,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1553,(R Z6390 u111 111),Z1553,Z1553⟩,Z2635,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4424 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5631 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6823,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z335 4),(R (R (R (R Z4988 u15 15) u32 32) u96 96) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1181,(R (R Z5786 u106 106) u124 124),Z1181,Z1181⟩,⟨Z2207,Z7477,Z2207,Z2207⟩,Z3195⟩,⟨⟨(R u68 Z589 68),Z5233,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1387,Z6178,Z1387,Z1387⟩,⟨Z2413,(R Z7805 u111 111),Z2413,Z2413⟩,Z3488⟩,⟨⟨(R u78 Z799 78),(R Z5465 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1601 u96 96),Z6473,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2690,Z3750⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4464 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1076,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1076,Z1076⟩,⟨(R Z1971 u110 110),Z6976,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z373 68),(R Z5034 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,(R Z5854 u124 124),Z1235,Z1235⟩,⟨Z2242,Z7576,Z2242,Z2242⟩,Z3259⟩,⟨⟨(R u78 Z633 78),(R Z5288 u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6245,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2499,Z3547⟩,⟨⟨Z891,(R (R Z5514 u32 32) u96 96),Z891,Z891⟩,⟨Z1734,Z6526,Z1734,Z1734⟩,(R u117 Z2738 117),Z3797⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4624,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1118,Z5680,Z1118,Z1118⟩,⟨(R (R u103 Z2027 103) u111 111),Z7242,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u78 (R u74 Z478 74) 78),Z5094,(R u78 (R u74 Z478 74) 78),(R u78 (R u74 Z478 74) 78)⟩,⟨Z1310,Z5982,Z1310,Z1310⟩,⟨(R Z2293 u124 124),(R Z7651 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3352⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z5351 u32 32) u96 96),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1499,Z6322,Z1499,Z1499⟩,Z2560,Z3594⟩,⟨⟨Z941,(R (R Z5589 u32 32) u96 96),Z941,Z941⟩,⟨(R u103 Z1802 103),(R Z6568 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u53 Z2759 53),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),(R (R Z5619 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),(R Z6686 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R (R Z4966 u15 15) u32 32) u96 96),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1161,(R Z5763 u106 106),Z1161,Z1161⟩,⟨(R u121 Z2125 121),Z7429,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z554 4),(R Z5168 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1352,Z6061,Z1352,Z1352⟩,⟨(R u46 Z2353 46),Z7718,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3427⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z5433 u32 32) u96 96) u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1571,Z6409,Z1571,Z1571⟩,Z2658,Z3696⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4436 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5635 u32 32) u96 96) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),(R Z6847 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z345 4),(R Z4993 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1192,(R Z5812 u120 120),Z1192,Z1192⟩,⟨Z2219,(R Z7486 u111 111),Z2219,Z2219⟩,Z3206⟩,⟨⟨Z618,(R (R Z5239 u32 32) u96 96),Z618,Z618⟩,⟨Z1393,Z6193,Z1393,Z1393⟩,⟨(R u46 Z2455 46),(R Z7834 u111 111),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3498⟩,⟨⟨(R u65 Z843 65),Z5481,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z6486,Z1659,Z1659⟩,(R Z2716 u124 124),Z3757⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4475 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1093,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1093,Z1093⟩,⟨(R Z1975 u110 110),(R Z7000 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2948 57)⟩,⟨⟨Z387,(R (R Z5044 u15 15) u124 124),Z387,Z387⟩,⟨(R u121 Z1265 121),(R Z5864 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2254,Z7595,Z2254,Z2254⟩,Z3293⟩,⟨⟨Z638,(R (R Z5314 u32 32) u96 96),Z638,Z638⟩,⟨Z1447,Z6262,Z1447,Z1447⟩,(R (R Z2503 u110 110) u111 111),Z3572⟩,⟨⟨Z903,(R (R (R Z5518 u32 32) u96 96) u124 124),Z903,Z903⟩,⟨Z1750,Z6537,Z1750,Z1750⟩,(R u117 Z2744 117),Z3805⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4676,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1124,(R Z5684 u124 124),Z1124,Z1124⟩,⟨Z2044,(R Z7292 u64 64),Z2044,Z2044⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z515 u15 15),(R (R Z5115 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u74 Z1317 74),Z5994,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u46 Z2299 46),(R Z7659 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3359⟩,⟨⟨Z732,(R Z5359 u120 120),Z732,Z732⟩,⟨Z1509,(R Z6337 u111 111),Z1509,Z1509⟩,Z2585,Z3632⟩,⟨⟨Z954,(R (R Z5593 u32 32) u96 96),Z954,Z954⟩,⟨Z1815,Z6606,Z1815,Z1815⟩,(R u117 Z2784 117),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,(R (R (R Z5608 u32 32) u96 96) u106 106),Z966,Z966⟩,⟨(R u4 Z1828 4),Z6630,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2789 117)⟩,⟨⟨(R Z250 u14 14),Z4704,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1129,Z5696,Z1129,Z1129⟩,⟨(R u103 Z2061 103),Z7338,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u57 Z3013 57)⟩,⟨⟨Z525,(R (R Z5121 u32 32) u96 96),Z525,Z525⟩,⟨(R u74 Z1328 74),(R Z6018 u111 111),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2310,Z7676,Z2310,Z2310⟩,Z3378⟩,⟨⟨Z739,(R Z5381 u106 106),Z739,Z739⟩,⟨Z1535,Z6350,Z1535,Z1535⟩,Z2608,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4201 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z6781,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u103 Z317 103),(R (R (R (R Z4981 u15 15) u32 32) u96 96) u106 106),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1169,(R Z5774 u106 106),Z1169,Z1169⟩,⟨Z2138,Z7447,Z2138,Z2138⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z5195 u32 32) u96 96),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1373,Z6082,Z1373,Z1373⟩,⟨(R u46 Z2362 46),Z7754,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3446⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5438 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1594,(R Z6438 u111 111),Z1594,Z1594⟩,Z2665,Z3729⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4448 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u46 Z1939 46),(R Z6871 u111 111),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z5019 u15 15) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1209,Z5823,Z1209,Z1209⟩,⟨Z2235,Z7510,Z2235,Z2235⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z5244 u32 32) u96 96) u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1410,Z6214,Z1410,Z1410⟩,⟨Z2463,(R (R Z7852 u64 64) u111 111),Z2463,Z2463⟩,Z3506⟩,⟨⟨Z859,(R Z5500 u124 124),Z859,Z859⟩,⟨(R u65 Z1694 65),Z6502,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2725 53),Z3784⟩⟩,⟨⟨⟨Z175,Z4508,Z175,Z175⟩,⟨Z1108,(R Z5666 u106 106),Z1108,Z1108⟩,⟨(R u103 Z2010 103),Z7204,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5073,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1276 121),Z5954,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2268,(R Z7630 u111 111),Z2268,Z2268⟩,Z3317⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z5344 u32 32) u96 96),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1472,Z6294,Z1472,Z1472⟩,(R u57 (R u53 Z2518 53) 57),Z3583⟩,⟨⟨(R Z915 u66 66),(R Z5543 u106 106),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1764 u66 66) u106 106),Z6549,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u117 Z2752 117),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R (R (R Z5612 u32 32) u96 96) u106 106),Z970,Z970⟩,⟨(R u4 Z1836 4),Z6654,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u78 Z262 78),(R Z4929 u15 15),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1137,(R (R Z5702 u120 120) u124 124),Z1137,Z1137⟩,⟨(R Z2082 u120 120),(R Z7397 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z3038 121)⟩,⟨⟨Z535,(R (R Z5125 u32 32) u96 96),Z535,Z535⟩,⟨Z1341,Z6034,Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7681 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3385⟩,⟨⟨Z748,Z5407,Z748,Z748⟩,⟨(R u78 Z1545 78),Z6370,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2613,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4320 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),(R Z6805 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u103 Z327 103),(R (R (R Z4985 u15 15) u32 32) u96 96),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1178,(R (R Z5780 u106 106) u124 124),Z1178,Z1178⟩,⟨Z2194,Z7472,Z2194,Z2194⟩,Z3158⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z5220,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1381,(R Z6100 u64 64),Z1381,Z1381⟩,⟨Z2402,(R Z7768 u64 64),Z2402,Z2402⟩,Z3472⟩,⟨⟨Z791,(R (R Z5442 u32 32) u96 96),Z791,Z791⟩,⟨Z1598,Z6462,Z1598,Z1598⟩,Z2671,Z3743⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,Z6940,Z1962,Z1962⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z367 68),(R Z5029 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5838,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2239,(R Z7530 u64 64),Z2239,Z2239⟩,Z3244⟩,⟨⟨(R u78 Z629 78),(R (R Z5273 u106 106) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1422,Z6234,Z1422,Z1422⟩,Z2472,Z3536⟩,⟨⟨Z885,(R (R (R Z5511 u32 32) u96 96) u106 106),Z885,Z885⟩,⟨Z1712,Z6514,Z1712,Z1712⟩,(R u53 Z2732 53),Z3792⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4600,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1115,(R Z5670 u106 106),Z1115,Z1115⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z7237 u64 64),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5089 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5974,Z1288,Z1288⟩,⟨(R Z2290 u106 106),(R Z7640 u111 111),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3331⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1496,Z6309,Z1496,Z1496⟩,(R u121 (R u117 Z2544 117) 121),Z3589⟩,⟨⟨Z935,Z5572,Z935,Z935⟩,⟨Z1789,Z6561,Z1789,Z1789⟩,(R u53 Z2756 53),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),(R Z6678 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u78 Z274 78),(R (R (R Z4953 u15 15) u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1155,(R Z5759 u106 106),Z1155,Z1155⟩,⟨(R u57 Z2095 57),Z7424,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3072⟩,⟨⟨Z543,(R Z5150 u106 106),Z543,Z543⟩,⟨Z1346,Z6050,Z1346,Z1346⟩,⟨(R u46 Z2349 46),(R Z7696 u64 64),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3422⟩,⟨⟨(R Z756 u111 111),Z5424,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1564,Z6394,Z1564,Z1564⟩,Z2646,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5632 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6824,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4989 u15 15) u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1182,Z5802,Z1182,Z1182⟩,⟨Z2210,(R Z7478 u64 64),Z2210,Z2210⟩,Z3197⟩,⟨⟨(R u68 Z590 68),(R (R Z5235 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1389,Z6182,Z1389,Z1389⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z7807 u64 64),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3489⟩,⟨⟨(R Z809 u96 96),(R Z5468 u106 106),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1602 u96 96),Z6474,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R (R Z2713 u120 120) u124 124),Z3753⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4465 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1087,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1087,Z1087⟩,⟨(R Z1972 u110 110),Z6977,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z377 68),(R Z5036 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),Z5855,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z7577 u64 64),Z2243,Z2243⟩,(R Z3260 u111 111)⟩,⟨⟨(R u78 Z634 78),Z5290,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1444 u124 124),Z6253,(R Z1444 u124 124),(R Z1444 u124 124)⟩,Z2500,Z3550⟩,⟨⟨Z895,(R (R Z5515 u32 32) u96 96),Z895,Z895⟩,⟨Z1735,(R Z6529 u64 64),Z1735,Z1735⟩,(R u117 Z2740 117),Z3799⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4644,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1121,Z5681,Z1121,Z1121⟩,⟨(R (R u103 Z2028 103) u111 111),Z7246,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2999⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u106 106),Z5097,(R (R u74 (R Z490 u66 66) 74) u106 106),(R (R u74 (R Z490 u66 66) 74) u106 106)⟩,⟨(R Z1311 u10 10),Z5983,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7655,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3353⟩,⟨⟨(R u78 Z692 78),(R Z5353 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1500,Z6325,Z1500,Z1500⟩,Z2576,Z3596⟩,⟨⟨Z942,(R (R Z5590 u32 32) u96 96),Z942,Z942⟩,⟨(R u103 Z1803 103),Z6578,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u53 Z2760 53),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R (R Z5620 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z6702 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2847 117)⟩,⟨⟨(R Z304 u39 39),(R Z4967 u15 15),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1162,(R (R Z5765 u106 106) u124 124),Z1162,Z1162⟩,⟨(R u121 Z2126 121),(R Z7431 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z555 4),Z5170,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1358,Z6062,Z1358,Z1358⟩,⟨(R u46 Z2354 46),(R Z7726 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3430⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5434 u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1590,Z6418,Z1590,Z1590⟩,Z2660,Z3719⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4440 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R (R Z5636 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,Z6857,Z1924,Z1924⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z346 4),(R Z4994 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1195,Z5817,Z1195,Z1195⟩,⟨Z2223,(R (R Z7487 u64 64) u111 111),Z2223,Z2223⟩,(R Z3207 u110 110)⟩,⟨⟨Z619,(R (R Z5240 u32 32) u96 96),Z619,Z619⟩,⟨Z1394,Z6194,Z1394,Z1394⟩,⟨(R u46 Z2456 46),(R (R Z7841 u64 64) u111 111),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3500⟩,⟨⟨(R u65 Z845 65),Z5483,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z6492 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2717 u120 120) u124 124),Z3775⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4480,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1098,(R (R Z5652 u32 32) u96 96),Z1098,Z1098⟩,⟨(R Z1976 u110 110),Z7190,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z5048 u15 15) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R Z5866 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2256,(R Z7596 u64 64),Z2256,Z2256⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨Z639,(R (R Z5327 u32 32) u96 96),Z639,Z639⟩,⟨Z1448,Z6266,Z1448,Z1448⟩,(R (R Z2504 u110 110) u111 111),Z3575⟩,⟨⟨Z908,(R (R Z5519 u32 32) u96 96),Z908,Z908⟩,⟨(R (R Z1760 u66 66) u106 106),Z6538,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u117 Z2745 117),Z3806⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4680 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1125,Z5685,Z1125,Z1125⟩,⟨(R Z2052 u39 39),Z7299,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 Z3003 57)⟩,⟨⟨Z517,(R (R (R Z5117 u32 32) u96 96) u106 106),Z517,Z517⟩,⟨(R u74 Z1320 74),Z5998,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u46 Z2300 46),(R Z7664 u111 111),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3372⟩,⟨⟨Z733,Z5361,Z733,Z733⟩,⟨Z1518,(R Z6338 u111 111),Z1518,Z1518⟩,Z2598,Z3633⟩,⟨⟨Z956,(R (R (R Z5594 u32 32) u96 96) u120 120),Z956,Z956⟩,⟨Z1818,Z6610,Z1818,Z1818⟩,(R u117 Z2785 117),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z967,(R (R (R Z5609 u32 32) u96 96) u106 106),Z967,Z967⟩,⟨(R u4 Z1831 4),Z6634,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2806⟩,⟨⟨Z251,(R (R (R Z4908 u15 15) u32 32) u96 96),Z251,Z251⟩,⟨Z1130,(R Z5698 u120 120),Z1130,Z1130⟩,⟨(R u103 Z2065 103),(R Z7342 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u57 Z3014 57)⟩,⟨⟨Z529,(R (R Z5122 u32 32) u96 96),Z529,Z529⟩,⟨(R u74 Z1330 74),Z6022,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2313,(R Z7677 u64 64),Z2313,Z2313⟩,Z3380⟩,⟨⟨Z742,Z5390,Z742,Z742⟩,⟨(R u78 Z1536 78),Z6358,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2609,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4203 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5625 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z6785,Z1871,Z1871⟩,(R Z2881 u64 64)⟩,⟨⟨Z321,(R (R (R Z4982 u15 15) u32 32) u96 96),Z321,Z321⟩,⟨Z1172,(R (R Z5775 u106 106) u120 120),Z1172,Z1172⟩,⟨(R u46 Z2141 46),Z7448,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z577 68),Z5202,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1375,(R Z6090 u111 111),Z1375,Z1375⟩,⟨(R u46 Z2365 46),(R Z7758 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3469⟩,⟨⟨(R u78 Z785 78),(R (R (R Z5439 u32 32) u96 96) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1595,Z6442,Z1595,Z1595⟩,Z2666,Z3732⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4449 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R (R Z5641 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u46 Z1942 46),(R Z6873 u64 64),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z361 68),(R Z5021 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1211,Z5826,Z1211,Z1211⟩,⟨(R Z2236 u111 111),(R Z7511 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z626 78),(R (R Z5245 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1415 u32 32),(R Z6222 u111 111),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u46 Z2465 46),Z3530⟩,⟨⟨Z864,Z5501,Z864,Z864⟩,⟨(R u65 Z1700 65),Z6506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2726 53),Z3786⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4556 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1110,(R Z5667 u106 106),Z1110,Z1110⟩,⟨(R u103 Z2013 103),(R Z7214 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5075 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5962,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2273,Z7635,Z2273,Z2273⟩,Z3319⟩,⟨⟨(R u78 Z680 78),(R (R Z5345 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1473,Z6298,Z1473,Z1473⟩,(R u57 (R u53 Z2524 53) 57),Z3585⟩,⟨⟨(R Z916 u66 66),Z5559,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1765,Z6550,Z1765,Z1765⟩,Z2753,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R Z6662 u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u78 Z263 78),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1146,(R Z5703 u120 120),Z1146,Z1146⟩,⟨Z2083,Z7399,Z2083,Z2083⟩,(R u121 Z3039 121)⟩,⟨⟨Z538,(R (R Z5126 u32 32) u96 96),Z538,Z538⟩,⟨Z1342,Z6038,Z1342,Z1342⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7685 u111 111),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3386⟩,⟨⟨(R Z753 u111 111),(R Z5413 u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u78 Z1546 78),Z6374,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2623,Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4352,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1905 117),Z6818,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2920 57)⟩,⟨⟨Z328,(R (R (R Z4986 u15 15) u32 32) u96 96),Z328,Z328⟩,⟨Z1179,(R Z5781 u106 106),Z1179,Z1179⟩,⟨Z2196,Z7474,Z2196,Z2196⟩,(R u46 Z3178 46)⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z5222 u32 32) u96 96),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1384,Z6170,Z1384,Z1384⟩,⟨Z2404,Z7774,Z2404,Z2404⟩,Z3473⟩,⟨⟨Z793,Z5449,Z793,Z793⟩,⟨Z1599,Z6466,Z1599,Z1599⟩,Z2677,Z3745⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4461 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R (R Z5645 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,(R Z6958 u64 64),Z1963,Z1963⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z371 68),(R Z5030 u15 15),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5839 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2240 u111 111),(R Z7556 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3246⟩,⟨⟨(R u78 Z631 78),Z5283,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1441 u96 96),Z6238,(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2497,Z3540⟩,⟨⟨Z887,(R (R Z5512 u32 32) u96 96),Z887,Z887⟩,⟨Z1726,(R Z6521 u111 111),Z1726,Z1726⟩,(R u53 Z2736 53),Z3793⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4608 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1116,Z5675,Z1116,Z1116⟩,⟨(R (R u103 Z2025 103) u111 111),Z7238,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 (R u74 Z467 74) 78),Z5090,(R u78 (R u74 Z467 74) 78),(R u78 (R u74 Z467 74) 78)⟩,⟨Z1290,Z5978,Z1290,Z1290⟩,⟨(R (R Z2291 u106 106) u124 124),Z7641,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3339⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1497,Z6310,Z1497,Z1497⟩,(R u121 (R u117 Z2550 117) 121),Z3591⟩,⟨⟨Z938,Z5575,Z938,Z938⟩,⟨(R Z1790 u39 39),Z6562,(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u53 Z2757 53),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R (R Z5617 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z6682,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R Z277 u66 66),(R Z4958 u15 15),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1157,(R Z5761 u106 106),Z1157,Z1157⟩,⟨(R u121 Z2121 121),Z7426,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3073 u64 64)⟩,⟨⟨Z546,(R Z5155 u106 106),Z546,Z546⟩,⟨Z1347,Z6054,Z1347,Z1347⟩,⟨(R u46 Z2350 46),Z7710,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3424⟩,⟨⟨(R Z757 u111 111),(R Z5428 u124 124),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1566,Z6402,Z1566,Z1566⟩,Z2648,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R Z5633 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6826 u111 111),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4990 u15 15) u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1186,(R Z5804 u124 124),Z1186,Z1186⟩,⟨Z2212,(R Z7480 u111 111),Z2212,Z2212⟩,Z3199⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1390,Z6186,Z1390,Z1390⟩,⟨(R (R Z2425 u15 15) u39 39),Z7810,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,Z3491⟩,⟨⟨(R u1 Z814 1),Z5476,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u96 96),(R Z6481 u111 111),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R (R Z2714 u120 120) u124 124),Z3754⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4467 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1088,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1088,Z1088⟩,⟨Z1973,(R Z6979 u111 111),Z1973,Z1973⟩,Z2946⟩,⟨⟨(R u68 Z378 68),(R Z5040 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R Z5858 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,Z7586,Z2245,Z2245⟩,(R Z3261 u111 111)⟩,⟨⟨(R u78 Z635 78),Z5297,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6254,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R (R Z2501 u110 110) u111 111),Z3566⟩,⟨⟨Z899,(R (R Z5516 u32 32) u96 96),Z899,Z899⟩,⟨Z1736,(R Z6530 u64 64),Z1736,Z1736⟩,(R u117 Z2741 117),Z3800⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4656,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1122,Z5682,Z1122,Z1122⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z7256 u64 64),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u57 Z3000 57)⟩,⟨⟨Z493,(R (R Z5102 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1313 u10 10),Z5989,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2295,(R Z7657 u111 111),Z2295,Z2295⟩,Z3355⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z5355,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1505,Z6326,Z1505,Z1505⟩,Z2581,Z3613⟩,⟨⟨Z944,(R (R Z5591 u32 32) u96 96),Z944,Z944⟩,⟨Z1805,(R Z6597 u64 64),Z1805,Z1805⟩,(R u53 Z2761 53),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4072 u15 15) u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),(R Z6710 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4971 u15 15),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1163,(R Z5766 u106 106),Z1163,Z1163⟩,⟨(R u121 Z2128 121),Z7432,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z563 4),Z5176,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,Z6070,Z1363,Z1363⟩,⟨(R u46 Z2356 46),(R Z7740 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3441⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z5435 u32 32) u96 96),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1591,Z6422,Z1591,Z1591⟩,Z2661,Z3725⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4441 u32 32) u96 96),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1053 117),(R (R Z5637 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1931,(R Z6860 u111 111),Z1931,Z1931⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z347 4),(R Z5000 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1198,Z5818,Z1198,Z1198⟩,⟨Z2224,(R Z7488 u64 64),Z2224,Z2224⟩,(R Z3208 u110 110)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5241 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1398,Z6202,Z1398,Z1398⟩,⟨(R u46 Z2458 46),(R Z7842 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3501⟩,⟨⟨(R u65 Z849 65),Z5493,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),Z6493,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2718 u120 120) u124 124),Z3776⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4484,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1101,(R Z5663 u106 106),Z1101,Z1101⟩,⟨(R u103 Z2004 103),Z7194,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5053 u15 15) u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1270 121),(R Z5867 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2258,Z7600,Z2258,Z2258⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z640,(R (R Z5340 u32 32) u96 96),Z640,Z640⟩,⟨Z1450,Z6270,Z1450,Z1450⟩,(R Z2505 u111 111),Z3579⟩,⟨⟨(R Z911 u66 66),(R (R Z5520 u32 32) u96 96),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1761 u66 66),Z6541,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u117 Z2747 117),Z3823⟩⟩,⟨⟨⟨Z225,(R Z4684 u124 124),Z225,Z225⟩,⟨Z1126,Z5687,Z1126,Z1126⟩,⟨Z2056,Z7301,Z2056,Z2056⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z518 u15 15),(R (R Z5118 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u74 Z1322 74),Z6002,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u46 Z2304 46),(R Z7666 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3373⟩,⟨⟨Z734,(R Z5376 u106 106),Z734,Z734⟩,⟨(R u78 Z1532 78),Z6342,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2601,Z3635⟩,⟨⟨Z958,(R (R (R Z5595 u32 32) u96 96) u124 124),Z958,Z958⟩,⟨(R u4 Z1822 4),(R Z6618 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2786 117),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26375 ok26375)
